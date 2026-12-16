"""Independent volume FEM of 208 conducting cubes. No graph data are used here."""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import time, json, argparse
from pathlib import Path
from itertools import product, combinations
import numpy as np
from scipy.sparse import coo_matrix,csc_matrix
from scipy.sparse.linalg import splu
from scipy.linalg import solve
ROOT=Path(__file__).resolve().parent
LD=np.longdouble
LC=np.clongdouble
SCALE=4096
KAPPA=12_000_000
DRIVE=np.array([(a,b) for a,b in combinations(range(16),2)
                if abs(a%4-b%4)+abs(a//4-b//4)==1])
I=(np.eye(16)[DRIVE[:,0]]-np.eye(16)[DRIVE[:,1]]).T
SENSE=[np.flatnonzero(i==0) for i in I.T]
CHANNEL=np.array([(a,b,p) for (a,b),rest in zip(DRIVE,SENSE) for p in rest])
assert CHANNEL.shape==(336,3)
def grid(n,d=3): return np.array(list(product(range(n),repeat=d)),int)
def unit_index(x,y,z): return x+4*y+16*z

def assembly(n):
    """Exact integer coefficients in hierarchical basis. n is the refinement."""
    assert n in (2,4)
    # Odd offset marks one rod axis. Coordinates are physical, prior to subdivision.
    metal=2*grid(4)
    rods=np.array([p for p in grid(7) if sum(p%2)==1])
    assert len(rods)==144
    cubes=np.vstack([metal,rods])
    origin=grid(n)
    corner=grid(2)
    pts=(n*cubes[:,None,None,:]+origin[None,:,None,:]+corner[None,None,:,:])
    radix=7*n+1
    key=np.array([1,radix,radix**2])
    ids,local=np.unique((pts@key).ravel(),return_inverse=True)
    local=local.reshape(208,n**3,8)
    xyz=(ids[:,None]//key)%radix
    # Every node in a metal cube gets an offset anchor and a small detail.
    # The cube at (6,6,6) has a zero anchor. Other unknowns remain nodal.
    in_node=np.all(xyz%(2*n)<=n,axis=1)
    anchor=np.all(xyz%(2*n)==0,axis=1)
    assert anchor.sum()==64 and in_node.sum()==64*(n+1)**3
    offset=unit_index(*(xyz//(2*n)).T)
    dof=np.full((len(ids),2),-1,dtype=int)
    weight=np.zeros_like(dof)
    mask=in_node&(offset!=63)
    dof[mask,0]=offset[mask];weight[mask,0]=SCALE
    dof[~anchor,1]=np.arange(63,len(ids)-1)
    weight[~anchor,1]=np.where(in_node[~anchor],1,SCALE)
    N=len(ids)-1
    # Q1 exact stiffness: 12*n*K has diagonal 4 and -1 between
    # vertices differing in at least two coordinates.
    iu,ju=np.where(np.triu((corner[:,None]!=corner).sum(2)>=2,1))
    assert len(iu)==16
    rows=[];cols=[];data=[]
    for k,conn in enumerate(local):
        a=conn[:,iu].ravel(); b=conn[:,ju].ravel()
        idx=np.hstack([dof[a],dof[b]])
        val=np.hstack([weight[a],-weight[b]])
        # integer factors of gradient differences, later coalesced exactly
        ij=(idx[:,:,None]*N+idx[:,None,:])
        keep=(idx[:,:,None]>=0)&(idx[:,None,:]>=0)
        rows.append(ij[keep]);cols.append(np.full(keep.sum(),k))
        data.append((val[:,:,None]*val[:,None,:])[keep])
    keys,rr=np.unique(np.concatenate(rows),return_inverse=True)
    coeff=coo_matrix((np.concatenate(data),(rr,np.concatenate(cols))),shape=(len(keys),208)).tocsr()
    coeff.eliminate_zeros()
    sel=np.diff(coeff.indptr)>0
    keys=keys[sel];coeff=coeff[sel]
    assert np.max(np.abs(coeff.data))<2**52
    coeff=coeff.astype(LD)
    # Unit-square trace mass, in lexicographic surface order.
    # 36*n^2 times mass is integral, as is 4*n^2 times the mean load.
    M=np.zeros(((n+1)**2,)*2,dtype=int)
    c=grid(2,2)
    for origin in grid(n,2):
        j=(origin+c)@np.array([n+1,1])
        M[np.ix_(j,j)]+=np.prod(1+(c[:,None]==c),axis=2)
    w=M.sum(0)//9
    assert np.all(w*9==M.sum(0)) and w.sum()==4*n*n
    Q=(4*n*n*M-9*np.outer(w,w))[1:,1:]
    P=Q.astype(LD)/(144*n**4*SCALE**2)
    T=np.zeros((N,16))
    face=[]
    for e in range(16):
        p=grid(n+1,2)+2*n*np.array([e%4,e//4])
        ids0=np.searchsorted(ids,p@key[:2])
        assert np.array_equal(xyz[ids0,:2],p)
        assert np.all(xyz[ids0,2]==0)
        assert dof[ids0[0],0]==e and dof[ids0[0],1]==-1
        jj=dof[ids0[1:],1]
        face.append(jj)
        T[jj,e]=w[1:]/(4*n*n*SCALE);T[e,e]=1
    face=np.array(face)
    assert len(np.unique(face))==face.size
    return dict(n=n,N=N,coeff=coeff,keys=keys,P=P,T=T,face=face,rods=rods)

def parameters(rods,k,corner):
    """New deterministic draws, including the process and defect band endpoints."""
    rng=np.random.default_rng(76400+corner*1000+k)
    tau=(.75,1.25,rng.uniform(.75,1.25))[corner]
    u0,u1=(1.,1.) if k==0 else ((.05,.2) if k<=48 else (5.,15.))
    u=(u0,u1,rng.uniform(u0,u1))[corner]
    lo=rods//2
    depth=lo[:,2]
    vertical=rods[:,2]%2==1
    g=np.array([1.,4.,8.,64.])[depth]
    g[vertical]=np.array([20.,18.,16.])[depth[vertical]]
    if k:
        target=vertical&(unit_index(*lo.T)==(k-1)%48)
        assert target.sum()==1
        g[target]*=u
    shift=rng.choice([-1.,1.],len(g)) if corner<2 else rng.uniform(-1.,1.,len(g))
    # Leave a tiny numerical guard inside the 0.1 percent envelope.
    g*= (1+.000999999*shift)/tau
    assert np.min(g)>.63
    span=(100,1000,1000)[corner]
    mag=.01*span**(np.stack([rng.permutation(16) for d in range(24)])/15)
    beta=(np.exp(1j*rng.uniform(0,np.pi/3,(24,16)))/mag).T
    assert beta.real.min()>0
    return np.r_[np.full(64,KAPPA),g],beta,[k,corner,tau,u,span]

def solve_fe(a,sigma,beta):
    n,N,coef,keys,P,T,jj=(a[k] for k in ('n','N','coeff','keys','P','T','face'))
    val=(coef@sigma.astype(LD))/(12*n*SCALE**2)
    ii=keys//N; kk=keys%N
    K=coo_matrix((val,(ii,kk)),shape=(N,N)).tocsr()
    F=T@I
    lu=splu(K.astype(float).tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.)
    # A low rank contact update on surface detail dofs only.
    j=jj.ravel()
    U=np.zeros((N,j.size));U[j,np.arange(j.size)]=1.
    V=lu.solve(U)
    A=V[j]
    X0=lu.solve(F)
    P64=P.astype(float)
    X=np.empty((N,24),complex)
    for d in range(24):
        H=(beta[:,d,None,None]*P64@A.reshape(16,-1,len(j))).reshape(A.shape)
        H.flat[::len(j)+1]+=1.
        y=(beta[:,d,None,None]*P64@X0[j,d].reshape(16,-1,1)).ravel()
        t=solve(H,y,check_finite=False)
        X[:,d]=X0[:,d]-V@t
    # Re-evaluate and refine the full FE residual in extended precision.
    def residual(X):
        r=F.astype(LC)-K@X
        r[jj]-=beta.astype(LC)[:,None,:]*(P@X[jj])
        return r
    X=X.astype(LC)
    r0=residual(X)
    X+=lu.solve(r0.real.astype(float))+1j*lu.solve(r0.imag.astype(float))
    r=residual(X)
    volt=T.T.astype(LD)@X
    transfer=np.array([volt[rest,d]-volt[rest,d].mean() for d,rest in enumerate(SENSE)]).ravel()
    raw=volt+I/beta.astype(LC)
    # Estimate residual recomputation error with absolute operands.
    # This check is conditional on conventional extended-precision arithmetic.
    eps=np.finfo(LD).eps
    assert eps<2e-19
    assert max(np.diff(K.indptr))<256 and max(np.diff(coef.indptr))<=8
    mag=np.abs(X.real)+np.abs(X.imag)
    work=abs(K)@mag+abs(F)
    work[jj]+=abs(beta.astype(LC))[:,None,:]*(abs(P)@mag[jj])
    # Include cancellation during coefficient aggregation, not only final |K|.
    tmp=(abs(coef)@sigma.astype(LD))/(12*n*SCALE**2)
    work+=coo_matrix((tmp,(ii,kk)),shape=(N,N)).tocsr()@mag
    mass=(abs(r.real)+abs(r.imag)).sum(axis=0)
    margin=512*eps*work.sum(axis=0)
    error=24*(45 if n==2 else 120)*np.max(mass+margin)+1.e-16
    return raw.T.astype(complex),transfer.astype(complex),np.array([
        np.max(abs(r0)),np.max(abs(r)),np.max(mass),np.max(margin),error],float)

def run(n,target,quick):
    start=time.monotonic()
    a=assembly(n)
    print('mesh',n,a['N'],'active dofs',a['keys'].size,'nonzeros',flush=True)
    print('max row',np.bincount(a['keys']//a['N']).max(),np.diff(a['coeff'].indptr).max(),flush=True)
    V=[];y=[];Z=[];materials=[];meta=[];errors=[]
    keys=[(c,k) for c in range(3) for k in range(97)]
    if n==4: keys=[(0,1),(1,96),(2,0),(2,54),(2,70),(2,48)]
    if quick:keys=keys[:2]
    for num,(c,k) in enumerate(keys):
        sigma,beta,m=parameters(a['rods'],k,c)
        v,t,r=solve_fe(a,sigma,beta)
        V.append(v);y.append(t);errors.append(r);materials.append(sigma);Z.append(beta.T);meta.append(m)
        if (num+1)%25==0 or n==4:print(num+1,time.monotonic()-start,flush=True)
    E=np.array(errors)
    print('max errors',E.max(axis=0),'elapsed',time.monotonic()-start,flush=True)
    np.savez_compressed(ROOT/target,raw=V,features=y,beta=Z,sigma=materials,meta=meta,errors=E,
                        rods=a['rods'],channel=CHANNEL,n=n,dofs=a['N'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=2)
    p.add_argument('--quick',action='store_true')
    p.add_argument('--out',default='solid.npz')
    a=p.parse_args()
    run(a.n,a.out,a.quick)

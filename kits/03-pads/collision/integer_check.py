"""Check existence of exact coincidences in the declared dyadic port model.

All matrix inequalities use integer arithmetic. Float64 GEMM only multiplies
small integer limbs with every product and partial sum exactly representable.
Floating-point inverse / Cholesky calculations propose witnesses, never bounds.
"""
import os
for k in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']: os.environ[k]='1'
import numpy as np
import scipy.linalg as la
from fractions import Fraction as F
from pathlib import Path
import json
if not __debug__: raise ValueError("run with assertions enabled")
# Exact signed-int64 dot products can replace the binary64 accelerator.
INTEGER_DOTS = os.environ.get('CEM_INTEGER_DOTS')=='1'

def mul40(A,B):
    """Exact floor of A B / 2^40 for the specified checked integer sizes."""
    assert A.dtype==B.dtype==np.int64
    assert A.shape[1]==B.shape[0] and 0<A.shape[1]<=2048
    beta=1<<20
    def split(M):
        assert -beta**3<=int(M.min())<=int(M.max())<beta**3
        return [np.ascontiguousarray(a,dtype=np.int64 if INTEGER_DOTS else 'd') for a in [M%beta,(M>>20)%beta,M>>40]]
    L,R=split(A),split(B)
    if INTEGER_DOTS: R=[np.asfortranarray(r) for r in R]
    # Every absolute dot sum <= 2048 * beta^2 = 2^51. Three dots in each
    # convolution digit fit int64. Normalize carries using arithmetic shifts.
    tail=0
    digits=[]
    for k in range(5):
        c=tail
        for j in range(max(0,k-2),min(k+1,3)):
            c=c+(L[j]@R[k-j]).astype(np.int64)
        tail=c>>20
        if k>=2: digits.append(c%beta)
    assert tail.min()>=-7 and tail.max()<=6
    return (((tail*beta+digits[2])*beta+digits[1])*beta+digits[0])

def rowmax(a):
    assert a.dtype==np.int64
    assert int(a.min())>-(1<<63)
    x=abs(a)
    if int(x.max())*x.shape[1]<(1<<63): return int(x.sum(1).max())
    return int(x.astype(object).sum(1).max())

def positive(K):
    """Check SPD of K/2^58 by a verified congruence."""
    assert np.array_equal(K,K.T)
    n=len(K)
    L=la.cholesky(K.astype('d')/2.**58,lower=True)
    T=np.rint(la.solve_triangular(L.T,np.eye(n))*2**22).astype(np.int64)
    V=mul40(K,T)
    Q=mul40(T.T,V)
    # Each entry of Q differs from T' K T / 2^80 by at most 1 + ||T'||/2^40.
    assert rowmax(Q-(1<<22)*np.eye(n,dtype=np.int64))+n*(1+F(rowmax(T.T),1<<40)) < 1<<22

def mass_positive(M):
    # Fraction-free Gaussian elimination. Positive leading principal minors.
    assert np.array_equal(M,M.T)
    M=M.astype(object)
    prev=1
    while len(M):
        p=M[0,0]
        assert p>0
        N=M[1:,1:]*p-M[1:,:1]*M[:1,1:]
        assert (N%prev==0).all()
        M=N//prev
        prev=p

def blocks(db):
    n=601
    for j in range(20):
        p,M=db['id%d'%j],db['M%d'%j]
        assert p.dtype==M.dtype==np.int64 and p.ndim==1 and M.shape==(len(p),len(p))
        mass_positive(M)
        assert len(np.unique(p))==len(p) and 0<=p.min()<=p.max()<=n-20
        W=np.zeros((len(p)+1,len(p)+1),dtype=np.int64)
        assert int(M.min())>=0 and int(M.max())*M.size < (1<<63)
        W[:-1,:-1]=M
        W[-1,:-1]=W[:-1,-1]=-M.sum(1)
        W[-1,-1]=M.sum()
        # Remove the last surface unknown, which is the fixed ground.
        keep=np.r_[np.flatnonzero(p!=n-20),len(p)]
        ids=np.r_[p[p!=n-20],n-20+j]
        assert len(np.unique(ids))==len(ids) and 0<=ids.min()<=ids.max()<n
        yield ids,W[np.ix_(keep,keep)].astype(object)

def make_A(S,patch,g):
    n=len(S)+20
    A=np.zeros((n,n),dtype=object)
    A[:-20,:-20]=S.astype(object)*(1<<54)
    k=np.zeros(n,dtype=object)
    for j,(p,M) in enumerate(patch):
        T=M*int(g[j])
        A[np.ix_(p,p)]+=T
        k[p]+=abs(T).sum(1)
    return A,int(max(k))

def forward(A,d):
    j=d if d<4 else d+4
    k=j+(4 if d<4 else 6)
    b=np.zeros(len(A),np.int64)
    b[-20+j],b[-20+k]=1,-1
    u=la.solve(A.astype('d')/2.**112,b/2000,assume_a='pos')
    return np.rint(u*2**60).astype(np.int64),b

def propose(S,patch,G,d):
    # One Newton correction for the proof center. Rechecked using integers.
    n=S.shape[-1]+20
    X=np.empty((2,n),dtype=np.int64)
    DX=np.zeros((2,n,20))
    DX0=np.zeros((2,n))
    for side in [0,1]:
        sign=1 if side==0 else -1
        A,k=make_A(S[side],patch,G[side])
        X[side],b=forward(A,d)
        r=2000*(A@X[side].astype(object))-b.astype(object)*(1<<172)
        W=np.zeros((n,21))
        W[:,0]=r.astype('d')/(2000*2.**172)
        for j,(p,M) in enumerate(patch):
            E=sign*int(G[side,j])*(M@X[side,p].astype(object))
            W[p,j+1]=E.astype('d')/2.**172
        e=la.solve(A.astype('d')/2.**112,W,assume_a='pos')
        DX0[side],DX[side]=e[:,0],e[:,1:]
    D=DX[0,-20:]-DX[1,-20:]
    y=(X[0,-20:]-X[1,-20:])/2.**60-(DX0[0,-20:]-DX0[1,-20:])
    delta=la.lstsq(D[:-1]-D[-1],y[:-1]-y[-1])[0]
    R=G+np.rint(G*np.stack([delta,-delta])).astype(np.int64)
    Y=X-np.rint((DX0+DX@delta)*2.**60).astype(np.int64)
    return R,Y

def test(S,patch,G,d,Y):
    assert S.shape==(2,581,581) and S.dtype==np.int64
    assert 0<=d<10 and G.shape==(2,20) and Y.shape==(2,601)
    assert G.dtype==Y.dtype==np.int64
    assert G.min()>(2<<50) and G.max()<(2000<<50)
    assert int(Y.min())>-(1<<60) and int(Y.max())<(1<<60)

    n=S.shape[-1]+20
    N=2*n+20
    assert N==1222
    K=np.zeros((N,N),dtype=np.int64)
    bound=0
    res=0
    diff=np.zeros(20,dtype=np.int64)
    Q=np.zeros((19,20))
    rows=np.arange(19)
    for side in [0,1]:
        A,k=make_A(S[side],patch,G[side])
        X=Y[side]
        _,b=forward(A,d)
        f=2000*(A@X.astype(object))-b.astype(object)*(1<<172)
        res=max(res,F(int(max(abs(f))),2000<<172))
        bound=max(bound,F(k,1<<112))
        sign=1 if side==0 else -1
        diff+=sign*X[-20:]
        L=side*n
        assert abs(A).max() < (1<<114)
        K[L:L+n,L:L+n]=(A>>54).astype(np.int64)
        for j,(p,M) in enumerate(patch):
            E=sign*int(G[side,j])*(M@X[p].astype(object))
            assert abs(E).max() < (1<<174)
            K[L+p,-20+j]=(E>>114).astype(np.int64)
        K[2*n+rows,L+n-20+rows]=sign*(1<<48)
        K[2*n+rows,L+n-1]=-sign*(1<<48)
        D=la.solve(K[L:L+n,L:L+n].astype('d'),K[L:L+n,-20:].astype('d'),assume_a='pos')
        Q+=sign*(D[-20:-1]-D[-1])
    # Pin the coordinate with largest entry in the approximate null vector.
    pin=int(np.argmax(abs(la.svd(Q)[2][-1])))
    K[-1,-20+pin]=1<<58
    res=max(res,F(int(abs(diff[:-1]-diff[-1]).max()),1<<70))
    T=np.rint(la.inv(K.astype('d')/2.**58)*2**22).astype(np.int64)
    tu=F(rowmax(T[:-20]),1<<22)
    tg=F(rowmax(T[-20:]),1<<22)
    E=mul40(K,T)-(1<<40)*np.eye(N,dtype=np.int64)
    q=F(rowmax(E)+N,1<<40)+F(N,1<<58)*max(tu,tg)
    rho=max(2*res,F(1,1<<67))
    factor=bound*tu*tg*rho
    rec=dict(drive=d,pin=pin,residual=float(res),q=float(q),nonlinear=float(factor),
             radius=float(rho),relative_g=float(tg*rho),absolute_u=float(tu*rho),
             lhs_ratio=float(res/rho+q+factor))
    print(rec,flush=True)
    assert res/rho+q+factor<1 and q+2*factor<1
    # The whole contraction ball stays in g in [2,2000], i.e., z in [0.0005,0.5].
    assert int(G.min())*(1-tg*rho)>=(2<<50) and int(G.max())*(1+tg*rho)<=(2000<<50)
    return rec

def getS(db,row,f):
    S=np.empty((2,581,581),dtype=np.int64)
    i,j=np.triu_indices(581)
    source=db['s%d%d'%(row,f)]
    assert source.shape==(2,len(i)) and source.dtype==np.int64
    S[:,i,j]=S[:,j,i]=source
    return S

def runpair(filename,row):
    with np.load(filename) as db:
        patch=list(blocks(db))
        results=[]
        G,Y=db['G'][row],db['Y'][row]
        for f in [0,1]:
            S=getS(db,row,f)
            for s in S: positive(s)
            for d in range(10):
                rec=test(S,patch,G[:,f,d],d,Y[:,f,d])
                rec.update(pair=row,frequency_index=f)
                results.append(rec)
    return results

if __name__=='__main__':
    import argparse
    from multiprocessing import Pool
    p=argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=1)
    args=p.parse_args()
    with Pool(args.jobs) as workers:
        data=workers.starmap(runpair,[('dyadic.npz',r) for r in range(6)])
    Path('proof.json').write_text(json.dumps(sum(data,[]),indent=2)+'\n')

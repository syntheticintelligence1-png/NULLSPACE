"""A stand-alone, cell-centered, 3D finite-volume forward problem.

Unknowns are center voltages, face currents and equipotential terminal voltages.
The solve uses no prediction tables, trial fields or inverse code.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import scipy.linalg as la
import scipy.sparse.linalg as spla
from scipy.fft import dctn,idctn
from pathlib import Path
ROOT=Path(__file__).resolve().parent
LENGTHS=(1,5,4,4,4,5,1)
TARGET=np.array([[1,0],[0,1],[-1,0],[0,-1]],float)

def eigvals(n):
    return 4*np.sin((np.pi/(2*n))*np.arange(n))**2

def slab(lam,nz):
    """Dirichlet-to-Neumann blocks of lam*I + path Laplacian with nz nodes."""
    assert nz>=2
    r=2*np.arcsinh(np.sqrt(np.maximum(lam,0))/2)
    p=nz-1
    nzr=r>1e-12
    den=-np.expm1(-2*p*r)
    den=np.where(nzr,den,1.)
    a=np.exp(-r)*(-np.expm1(-2*(p-1)*r))/den
    b=np.exp(-(p-1)*r)*(-np.expm1(-2*r))/den
    return np.where(nzr,1+lam-a,1/p), -np.where(nzr,b,1/p)

def axial(n,sigma,lengths=LENGTHS):
    """Return the 3D discrete body end map from incoming cell currents."""
    assert np.shape(sigma)==(len(lengths),) and np.min(sigma)>0
    lam=eigvals(n)
    lam=lam[:,None]+lam[None,:]
    cache={}
    for i,(count,s) in enumerate(zip(lengths,sigma)):
        if count not in cache:
            cache[count]=slab(lam,count*n)
        e,f=[a*(s/n) for a in cache[count]]
        if i==0:
            a,b,d=e,f,e
        else:
            g=2/(n*(1/sigma[i-1]+1/s))
            det=d*e+g*(d+e)
            a,b,d=a-b**2*(e+g)/det,-b*f*g/det,e-f**2*(d+g)/det
    det=a*d-b*b
    assert np.min(det.ravel()[1:])>0
    det[0,0]=1
    aa,bb,dd=d/det,-b/det,a/det
    # Neumann nullspace. The top and bottom mean potentials sum to zero.
    r0=n*sum((n*l-1)/s for l,s in zip(lengths,sigma))
    r0+=n*.5*sum(1/u+1/v for u,v in zip(sigma,sigma[1:]))
    aa[0,0]=dd[0,0]=r0/4
    bb[0,0]=-r0/4
    def body(x):
        lo,hi=dctn(x,axes=(1,2),norm='ortho')
        return idctn(np.stack([aa*lo+bb*hi,bb*lo+dd*hi]),axes=(1,2),norm='ortho')
    return body

def lateral(n,sigma,lengths=LENGTHS):
    """FV body for slabs with density varying along y and z. x is homogeneous."""
    assert np.shape(sigma)==(len(lengths),n) and np.min(sigma)>0
    blocks=[]
    # Diagonalize the weighted harmonic transverse conductance per slab.
    for l,s in zip(lengths,sigma):
        h=np.sqrt(s/n)
        y_g=2/(n*(1/s[:-1]+1/s[1:]))
        L=np.diag(np.r_[y_g,0]+np.r_[0,y_g])-np.diag(y_g,1)-np.diag(y_g,-1)
        vals,U=la.eigh(L/np.outer(h,h))
        assert abs(vals[0])<1e-10
        vals[0]=0.
        blocks.append((h[:,None]*U,*slab(vals[None,:]+eigvals(n)[:,None],n*l)))
    H=[]
    for j in range(n):
        for i,(U,E,F) in enumerate(blocks):
            e=(U*E[j])@U.T
            f=(U*F[j])@U.T
            if i==0:
                a,b,d=e,f,e
            else:
                g=np.diag(2/(n*(1/sigma[i-1]+1/sigma[i])))
                t=np.block([[d+g,-g],[-g,e+g]])
                w=la.block_diag(b,f)
                m=la.block_diag(a,e)-w@la.solve(t,w.T,assume_a='pos')
                a,b,d=m[:n,:n],m[:n,n:],m[n:,n:]
        t=np.block([[a,b],[b.T,d]])
        if j==0:
            # Pin the mean on the union of both complete end cell layers.
            P=np.ones_like(t)/(2*n)
            r=la.inv(t+P)-P
        else:
            r=la.inv(t)
        assert abs(r-r.T).max()<1.e-8
        H.append((r+r.T)/2)
    H=np.array(H)
    def body(x):
        f=dctn(x,axes=(1,),norm='ortho').transpose(1,0,2).reshape(n,2*n)
        u=np.einsum('ijk,ik->ij',H,f).reshape(n,2,n).transpose(1,0,2)
        return idctn(u,axes=(1,),norm='ortho')
    return body

def pads(n,mask):
    """Area-exact masks; IDs are integers or -1 for insulating."""
    assert n%16==0 or (n==8 and not np.any(mask))
    m=3*n//8
    area=m*n
    W=np.full((2,n,n),-1,int)
    x,y=np.indices((m,n))
    for e,k in enumerate(mask):
        # u increases from the outer edge to the gap for each contact.
        p=e//2
        X=n-1-x if e%2 else x
        if k==0: keep=(x>=0)
        elif k in [1,2,3,4]:
            keep=((x<m//2)==bool((k-1)%2))&((y<n//2)==bool((k-1)//2))
        elif k==5: keep=y<n//4
        elif k==6: keep=y>=3*n//4
        elif k==7: keep=(y>=3*n//8)&(y<5*n//8)
        elif k==8: keep=(x>=m//2)|(y<n//2)
        elif k==9: keep=(y<n//4)|(y>=3*n//4)
        elif k==10: keep=(((x>=m//2).astype(int)+y//(n//4))%2==0)
        elif k==11: keep=(y>=n//4)&(y<3*n//4)
        else: raise ValueError(k)
        assert keep.sum()>=area//4 and np.all(W[p,X[keep],y[keep]]==-1)
        W[p,X[keep],y[keep]]=e
    return W

def mapping(n,sigma,z,mask,body=None):
    s=np.array(sigma)
    if body is None:
        body=axial(n,s) if s.ndim==1 else lateral(n,s)
    caps=s[[0,-1]]
    if s.ndim==2:
        assert np.all(caps==caps[:,:1])
        caps=caps[:,0]
    Z=np.array(z,complex)
    assert Z.shape==(4,) and np.min(Z.real)>=0.
    # CEM specific impedance in series with each end half-cell.
    coeff=n**2*(Z+1/(2*n*np.repeat(caps,2)))
    W=pads(n,mask)
    flat=W.ravel()
    index=np.flatnonzero(flat>=0)
    e=flat[index]; count=np.bincount(e,minlength=4)
    def means(q):
        return (np.bincount(e,weights=q.real)+1j*np.bincount(e,weights=q.imag))/count
    def project(q): return q-means(q)[e]
    def G(q):
        w=np.zeros(W.size,complex)
        w[index]=q
        return body(w.reshape(W.shape)).ravel()[index]
    c=coeff[e]
    def matvec(q): return q+project(G(q))/c
    A=spla.LinearOperator((len(e),len(e)),matvec=matvec,dtype=complex)
    cols=[]; its=[]; err=[]; bal=[]
    for j in range(2):
        q0=(TARGET[:,j]/count)[e].astype(complex)
        log=[]
        q,info=spla.gmres(A,-project(G(q0))/c,rtol=2e-11,atol=2e-15,
                           restart=45,maxiter=20,callback=log.append,callback_type='pr_norm')
        if info: raise RuntimeError(f'GMRES status {info}')
        q=q0+project(q)
        t=G(q)+c*q
        cols.append(TARGET.T@means(t))
        its.append(len(log))
        err.append(np.max(np.abs(project(t))))
        bal.append(np.max(abs(means(q)*count-TARGET[:,j])))
    M=np.stack(cols,axis=1)
    assert max(err)<1.e-8 and max(bal)<2e-11 and abs(M[0,1]-M[1,0])<3e-8
    return M,max(err),max(bal),max(its)

if __name__=='__main__':
    import time
    for n in (16,32,64,96):
        sigma=np.array([3.,1.,.25,1.,1/7,1.,3.])
        z=np.array([.001,.01,.1,1.])*np.exp(-.7j)
        a=[4,6,7,10]
        t=time.perf_counter()
        V,*r=mapping(n,sigma,z,a)
        print(n,'time',time.perf_counter()-t,V,r,flush=True)
        if n<=64:
            W,*_=mapping(n,np.repeat(sigma[:,None],n,axis=1),z,a)
            print('block difference',abs(W-V).max(),flush=True)
            assert abs(W-V).max()<2e-8

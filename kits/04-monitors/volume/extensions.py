"""Independent direct finite-volume stress tests with a substrate or explicit joints.
No inverse code, trial field or axial solver is used. Real contact resistances."""
import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:os.environ[k]='1'
from pathlib import Path
import numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
import csv
BASE=Path(__file__).resolve().parent
def run(b,j,n, *, neck=None):
    m=n//2
    if b=='W':
        k=3.132
        halo=np.array([.0625,.125,.25,.5,1,2.5625])
        h=np.r_[halo[::-1],np.ones(n)/n,halo]
        assert sum(h)==10
        w=6
        v=[1/k,1,4 if j&1 else 1,1,7 if j&2 else 1,1,1/k]
        dz=np.full(24*m,1/m)
        rho=np.full((len(dz),len(h),len(h)),.01/54.e-9)
        rho[:,w:w+n,w:w+n]=np.repeat(v,np.array([1,5,4,4,4,5,1])*m)[:,None,None]
    else:
        k=8.7;w=0
        h=np.ones(n)/n
        dz=[];rv=[];ix=[]
        for a,(r,l) in enumerate(zip([1/k,1,4 if j&1 else 1,1,1.04/.15 if j&2 else 1,1,1/k],
                                  [2,9.9535,7.969,7.969,7.969,9.9535,2])):
            if a:
                ix.append(len(rv))
                dz.extend([.0015,.0125,.0015])
                rv.extend([.07/.15,.132/.15,.07/.15])
            count=round(l*m/2)
            dz.extend([l/(2*count)]*count);rv.extend([r]*count)
        dz=np.array(dz)
        assert abs(sum(dz)-24)<1e-10
        rho=np.broadcast_to(np.array(rv)[:,None,None],(len(dz),n,n)).copy()
        if b=='joint':
            for t,r in enumerate(ix[1:-1]):
                # One open 1/16 corner at each interior bond. No bypass through voids.
                u=slice(0,n//4) if t%2==0 else slice(-n//4,None)
                v=slice(0,n//4) if t<2 else slice(-n//4,None)
                rho[r:r+3,u,v]=np.inf
    if neck is not None:
        assert b=='W' and j==0
        name,factor=neck
        rho[:,w:w+n,w:w+n]*=factor
        def cut(lo,hi,width,start=0):
            rho[lo*m:hi*m,w+start:w+start+width,w:w+n]=.01/54.e-9
        if name=='front':cut(6,10,5*n//8)
        elif name=='back':cut(14,18,5*n//8)
        elif name=='split':
            cut(4,6,5*n//8);cut(17,19,5*n//8,3*n//8)
        elif name=='wide':cut(10,14,7*n//8)
        elif name=='small':cut(10,11,n//8)
        elif name=='shift':
            for t in range(9,13):cut(t,t+1,5*n//8,(t-9)*n//8)
        elif name!='clean':raise ValueError()
        b=name
    active=np.isfinite(rho)
    idx=np.cumsum(active.ravel()).reshape(rho.shape)-1
    N=int(idx.max())
    grid=[dz,h,h];a=[];c=[];g=[]
    for s in range(3):
        f=np.moveaxis(rho,s,0); ii=np.moveaxis(idx,s,0)
        hh=grid[s][:,None,None]
        S=np.multiply.outer(*(grid[q] for q in range(3) if q!=s))
        gg=2*S[None]/(hh[1:]*f[1:]+hh[:-1]*f[:-1])
        ok=gg>0
        a.append(ii[:-1][ok]);c.append(ii[1:][ok]);g.append(gg[ok])
    zvals=[.001,.03,.1,1.]
    for t in range(4):
        z=0 if t<2 else -1
        mask=np.zeros(rho.shape[1:],bool)
        x=w if t%2==0 else w+5*n//8
        y=w if t in [0,3] else w+3*n//4
        mask[x:x+3*n//8,y:y+n//4]=True
        a.append(idx[z][mask])
        c.append(np.full(mask.sum(),N+1+t))
        g.append((1/n**2)/(zvals[t]+rho[z][mask]*dz[z]/2))
    i,l,hg=map(np.concatenate,[a,c,g])
    A=sp.coo_matrix((np.r_[hg,hg,-hg,-hg],(np.r_[i,l,i,l],np.r_[i,l,l,i])),shape=(N+5,N+5)).tocsc()
    B=np.zeros((N+5,2));B[-4:]=np.array([[1,0],[0,1],[-1,0],[0,-1]])
    lu=sla.splu(A[:-1,:-1],permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options={'SymmetricMode':True})
    U=np.vstack([lu.solve(B[:-1]),np.zeros(2)])
    def residual():
        r=B.copy()
        q=hg[:,None]*(U[i]-U[l])
        np.add.at(r,i,-q);np.add.at(r,l,q)
        return r
    for _ in range(2): U[:-1]+=lu.solve(residual()[:-1])
    err=np.max(abs(residual()).sum(0))
    Z=B.T@U
    assert err<1e-6 and abs(Z[0,1]-Z[1,0])<1e-8
    return [b,j,n,N+1,Z[1,0],Z[1,0]/(1+Z[1,1]/1e5),Z[0,0],Z[1,1],err]
if __name__=='__main__':
    assert __debug__
    with open(BASE/'extensions.csv','w') as f:
        wr=csv.writer(f);wr.writerow(['test','code','n','cells','open','loaded','force_self','sense_self','residual'])
        for n in [8,16]:
            for b in ['uniform','joint','W']:
                for j in range(4):
                    r=run(b,j,n);print(r,flush=True);wr.writerow(r);f.flush()

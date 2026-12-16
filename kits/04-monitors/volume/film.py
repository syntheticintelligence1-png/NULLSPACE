"""Thin rectangular rail. Direct 3D solve with edge contacts. No inverse imports."""
import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:os.environ[k]='1'
import numpy as np, scipy.sparse as sp,scipy.sparse.linalg as sla
from pathlib import Path
import csv
def run(n,m,j):
    t=.025  # thickness / width
    x=np.array([1/3,1,4 if j&1 else 1,1,7 if j&2 else 1,1,1/3])
    rho=np.repeat(x,np.array([1,5,4,4,4,5,1])*n)
    N=24*n*n*m
    I=np.arange(N).reshape(24*n,n,m)
    R=np.broadcast_to(rho[:,None,None],I.shape)
    a=[];b=[];c=[]
    # resistance unit rho_ref / thickness
    hh=np.array([1/n,1/n,t/m])
    for k,h in enumerate(hh):
        f=np.moveaxis(I,k,0);r=np.moveaxis(R,k,0)
        a.append(f[:-1].ravel());b.append(f[1:].ravel())
        c.append((2*np.prod(hh)/(t*h*h*(r[:-1]+r[1:]))).ravel())
    for e,z in enumerate([.001,.1,.01,1.]):
        end=0 if e<2 else -1
        u=0 if e%2==0 else 5*n//8
        f=I[end,u:u+3*n//8,:]
        if e in (0,3): f=f[:,:m//4]
        a.append(f.ravel());b.append(np.full(f.size,N+e))
        c.append(np.full(f.size,1/(n*m*(z+1/(6*n)))))
    lo,hi,w=map(np.concatenate,[a,b,c])
    A=sp.coo_matrix((np.r_[w,w,-w,-w],(np.r_[lo,hi,lo,hi],np.r_[lo,hi,hi,lo])),shape=(N+4,N+4)).tocsc()
    B=np.zeros((N+4,2));B[-4:]=np.array([[1.,0],[0,1],[-1,0],[0,-1]])
    lu=sla.splu(A[:-1,:-1],permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0)
    U=np.vstack([lu.solve(B[:-1]),np.zeros(2)])
    def resid():
        f=B.copy();q=w[:,None]*(U[lo]-U[hi])
        np.add.at(f,lo,-q);np.add.at(f,hi,q)
        return f
    for _ in range(2):U[:-1]+=lu.solve(resid()[:-1])
    z=B.T@U
    assert abs(z[0,1]-z[1,0])<1e-7
    return ['print',j,n,N,z[1,0],z[1,0]/(1+z[1,1]/1e5),z[0,0],z[1,1],abs(resid()).sum(0).max()]
if __name__=='__main__':
    with open(Path(__file__).resolve().parent/'film.csv','w') as f:
        w=csv.writer(f);w.writerow(['test','code','n','cells','open','loaded','force_self','sense_self','residual'])
        for n in [16,32]:
            for j in range(4):
                v=run(n,4,j);print(v,flush=True);w.writerow(v);f.flush()

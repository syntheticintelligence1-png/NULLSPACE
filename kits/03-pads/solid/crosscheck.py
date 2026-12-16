"""Independent direct nodal assembly check on selected drives via Gaussian integration."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
import numpy as np
from itertools import product
from scipy.sparse import coo_matrix, bmat, csc_matrix
from scipy.sparse.linalg import splu
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
def elem(d,n):
    corners=np.array(list(product([0,1],repeat=d)))
    p=np.array(list(product([.5-.5/np.sqrt(3),.5+.5/np.sqrt(3)],repeat=d)))
    values=np.where(corners[None,:,:]==1,p[:,None,:],1-p[:,None,:])
    phi=values.prod(2)
    der=phi[:,:,None]*(2*corners[None,:,:]-1)*n/values
    return corners,(np.einsum('qia,qja->ij',der,der) if d==3 else phi.T@phi)/(2*n)**d

def reference(a):
    n=int(a['n'])
    blocks=np.vstack([np.array(list(product([0,2,4,6],repeat=3))),a['rods']])
    corner,L=elem(3,n)
    cells=(blocks[:,None,None,:]*n+np.array(list(product(range(n),repeat=3)))[None,:,None,:]+corner[None,None,:,:])
    ids,ix=np.unique(cells.reshape(-1,3),axis=0,return_inverse=True)
    ix=ix.reshape(-1,8)
    addr={tuple(v):i for i,v in enumerate(ids)}
    N=len(ids)
    Krow=np.broadcast_to(ix[:,:,None],(len(ix),8,8)).ravel()
    Kcol=np.broadcast_to(ix[:,None,:],(len(ix),8,8)).ravel()
    corner,M=elem(2,n)
    F=[]
    for e in range(16):
        for x,y in product(range(n),repeat=2):
            pos=corner+[2*n*(e%4)+x,2*n*(e//4)+y]
            F.append([addr[(u,v,0)] for u,v in pos]+[N+e])
    F=np.array(F)
    row=np.broadcast_to(F[:,:,None],(len(F),5,5)).ravel()
    col=np.broadcast_to(F[:,None,:],(len(F),5,5)).ravel()
    MM=np.block([[M,-M.sum(1,keepdims=True)],[-M.sum(0,keepdims=True),np.array([[M.sum()]])]])
    max_diff=0.;max_res=0.
    for j in [0,96,249]:
        val=(np.repeat(a['sigma'][j],n**3)[:,None,None]*L).ravel()
        bulk=coo_matrix((val,(Krow,Kcol)),shape=(N+16,N+16)).tocsc()
        for d in [0,7,17,23]:
            face=coo_matrix(((np.repeat(a['beta'][j,d],n**2)[:,None,None]*MM).ravel(),(row,col)),
                            shape=(N+16,N+16)).tocsc()
            A=(bulk+face)[1:,1:]
            b=np.zeros(len(ids)+15,dtype=complex)
            p,q,_=a['channel'][14*d]; b[N-1+p]=1;b[N-1+q]=-1
            u=splu(A,permc_spec='MMD_AT_PLUS_A').solve(b)
            max_res=max(max_res,max(abs(A@u-b)))
            dif=u[-16:]-a['raw'][j,d]
            max_diff=max(max_diff,max(abs(dif-dif.mean())))
    return dict(comparisons=12,max_abs_linear_residual=max_res,max_abs_centered_voltage_difference=max_diff)
if __name__=='__main__':
    r=reference(dict(np.load(ROOT/'solid.npz')))
    print(r)
    assert r['max_abs_centered_voltage_difference']<1.e-7
    (ROOT/'crosscheck.json').write_text(json.dumps(r,indent=2)+'\n')

"""Standalone P1 CEM on a tetrahedral prism mesh. No external model data."""
import os
for key in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS']:
    os.environ[key]='1'
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu
from itertools import permutations
from pathlib import Path
import csv
ROOT=Path(__file__).resolve().parent
H=100000.
K=8.7

def material(label,variant):
    rho=np.array([1/K,1,4 if label&1 else 1,1,1.04/.15 if label&2 else 1,1,1/K])
    if variant==0:
        z=np.array([.1,100,1.2,6])*np.exp(1j*np.deg2rad([-30,-50,-18,-8]))
    else:
        rho*=np.array([1.05,.95,1.05,.95,.96,1.05,.95])
        z=np.array([70,.7,7,.07])*np.exp(1j*np.deg2rad([-53,-3,-17,-35]))
    return rho,z

def bulk(n,rho):
    # Each brick is the union of the six coordinate-order tetrahedra.
    # Its local stiffness is the sum of the six P1 gradient products.
    X=np.indices((2,2,2)).reshape(3,8).T
    D=np.zeros((8,8))
    for p in permutations(range(3)):
        path=np.vstack((np.zeros(3),np.cumsum(np.eye(3)[list(p)],axis=0)))
        idx=(path@[4,2,1]).astype(int)
        P=np.column_stack([np.ones(4),path])
        G=np.linalg.inv(P)[1:]
        D[np.ix_(idx,idx)]+=abs(np.linalg.det(P))*(G.T@G)/(6*n)
    assert np.max(abs(D.sum(1)))<1.e-14
    # Node order axial, x, y.
    V=np.arange((24*n+1)*(n+1)**2).reshape(24*n+1,n+1,n+1)
    A=V[:-1,:-1,:-1]
    sig=1/np.repeat(rho,np.array([1,5,4,4,4,5,1])*n)
    off=X@np.array([(n+1)**2,n+1,1])
    # Assemble stiffness edge weights. The diagonal is fixed by zero row sums.
    dd=[];rr=[];cc=[]
    for i,j in zip(*np.nonzero(np.triu(D,1))):
        rr.append((A+off[i]).ravel())
        cc.append((A+off[j]).ravel())
        dd.append(np.broadcast_to(D[i,j]*sig[:,None,None],A.shape).ravel())
    B=sp.coo_matrix((np.concatenate(dd),(np.concatenate(rr),np.concatenate(cc))),
                    shape=(V.size+4,V.size+4)).tocsr()
    B=B+B.T
    return V,B-sp.diags(B@np.ones(B.shape[0]))

def surfaces(n,V,z):
    # Triangle CEM energy integral of (u-U)(v-V)/z, including the metal unknown.
    T=np.vstack([np.eye(3),-np.ones((1,3))])
    D=T@(np.eye(3)+np.ones((3,3)))@T.T/(24*n*n)
    ii=[];jj=[];xx=[]
    areas=[]
    for e in range(4):
        face=V[0 if e<2 else -1]
        count=0
        for i in range(n):
            x=8*(i if e%2==0 else n-1-i)//n
            if x>=3: continue
            for j in range(n):
                y=8*j//n
                keep=(x<2 or y<2, x<1 or 2<=y<5, 1<=y<5 or x==2 and y>=5, x>=1 and 2<=y<7)
                if not keep[e]: continue
                a,b,c,d=face[i,j],face[i,j+1],face[i+1,j],face[i+1,j+1]
                for f in ([a,b,d],[a,c,d]):
                    nodes=np.array(f+[V.size+e])
                    ii.extend(np.repeat(nodes,4))
                    jj.extend(np.tile(nodes,4))
                    xx.extend(D.ravel()/z[e])
                    count+=1
        areas.append(count/(2*n*n))
    assert np.array_equal(areas,np.array([18,14,15,10])/64)
    return sp.coo_matrix((xx,(ii,jj)),shape=(V.size+4,V.size+4)).tocsr()

def solve(n,label,variant):
    assert n%8==0
    rho,z=material(label,variant)
    V,B=bulk(n,rho)
    G=B+surfaces(n,V,z)
    del B
    P=np.array([[1.,0.],[0.,1.],[-1.,0.],[0.,-1.]])
    J=np.zeros((G.shape[0],2),complex)
    J[-4:]=P
    # Ground a bulk corner, retain all four metal unknowns.
    F=splu(G[1:,1:].tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.)
    U=np.zeros_like(J)
    U[1:]=F.solve(J[1:])
    Z=P.T@U[-4:]
    Y=Z[1,0]/(1+Z[1,1]/H)
    u=U[:,0]-U[:,1]*(Y/H)
    t=P.T@u[-4:]
    err=G@u-J[:,0]
    err[-4:]+=P[:,1]*(t[1]/H)
    res=float(max(np.max(abs(err)),np.max(abs(G@U-J))))
    assert res<2e-8 and abs(t[1]-Y)<1e-9 and abs(Z[0,1]-Z[1,0])<1e-7
    return [n,K,label,variant,V.size,6*24*n**3,Z[1,0].real,Z[1,0].imag,Y.real,Y.imag,t[0].real,t[0].imag,res]

def run():
    if not __debug__: raise RuntimeError("Do not disable assertions")
    with (ROOT/'p1.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('n,k,label,variant,nodes,tetrahedra,open_re,open_im,loaded_re,loaded_im,compliance_re,compliance_im,residual'.split(','))
        for n in (8,16):
            for variant in (0,1):
                for code in range(4):
                    row=solve(n,code,variant)
                    print(row,flush=True)
                    w.writerow(row)
                    f.flush()
if __name__=='__main__': run()

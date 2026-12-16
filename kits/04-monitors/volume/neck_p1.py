"""Conforming heterogeneous P1 tetrahedra with a tungsten neck in bare silicon."""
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
K=3.132
SI=54e-9/.01

def mesh(n):
    assert n in [8,16]
    r=[.125,.375,1.,3.] if n==8 else [.0625,.1875,.5,1.25,2.5]
    h=np.r_[r[::-1],np.full(n,1/n),r]
    z=[]
    for j in range(48):
        mid=(j+.5)/2
        finer=mid<1 or mid>23 or any(abs(mid-v)<.5 for v in (6,10,14,18))
        m=n//2 if finer else n//8
        z.extend([.5/m]*m)
    assert sum(h)==10 and sum(z)==24
    return np.array(z),h,len(r)

def data(n,case,var):
    dz,h,w=mesh(n)
    z=np.cumsum(dz)-dz/2
    x=np.cumsum(h)-h/2-4.5
    area=(x>0)&(x<1)
    core=area[None,:,None]&area[None,None,:]
    cap=(z<1)|(z>23)
    factor=(1.,.95,1.05)[var]
    s=np.where(core,np.where(cap[:,None,None],K,1.)/factor,SI)
    in_a=((z>=6)&(z<10))[:,None,None]
    in_b=((z>=14)&(z<18))[:,None,None]
    cut_a=(x<5/8)[None,:,None]
    cut_b=(x>=3/8)[None,None,:]
    cuts={'intact':False,'a':in_a&cut_a,'b':in_b&cut_b,'ab':(in_a&cut_a)|(in_b&cut_b),
          'severe':in_a&(x<3/4)[None,:,None],'mild':in_a&(x<1/4)[None,:,None]}
    s=np.where(core&cuts[case],SI,s)
    conductive_area=(s>0.01).sum((1,2))/n**2
    ratio=float(conductive_area.min())
    assert np.isclose(ratio,dict(intact=1,a=.375,b=.375,ab=.375,severe=.25,mild=.75)[case])
    if var==0:
        contact=np.array([.1,100,1.2,6])*np.exp(1j*np.deg2rad([-30,-50,-18,-8]))
    elif var==1:
        contact=np.array([.1,100,.1,100])*np.exp(1j*np.deg2rad([-30,0,-30,0]))
    else:
        contact=np.array([100,.1,100,.1])*np.exp(1j*np.deg2rad([-30,-45,0,-10]))
    return dz,h,w,s,contact,ratio,factor

def assemble(dz,h,s):
    lengths=(dz,h,h)
    shape=tuple(np.array(s.shape)+1)
    V=np.arange(np.prod(shape)).reshape(shape)
    a=V[:-1,:-1,:-1]
    stride=np.array(V.strides)//V.itemsize
    # On a coordinate-order simplex, successive nodal differences divided
    # by their respective edge lengths give the three exact gradient components.
    # First count occurrences of each oriented edge in a brick.
    edges={}
    for order in permutations(range(3)):
        at=0
        for ax in order:
            edges[at,ax]=edges.get((at,ax),0)+1
            at+=stride[ax]
    assert len(edges)==12 and sum(edges.values())==18
    volume=dz[:,None,None]*h[None,:,None]*h[None,None,:]/6
    ii=[];jj=[];vv=[]
    for (base,axis),count in edges.items():
        size=lengths[axis].reshape([-1 if d==axis else 1 for d in range(3)])
        ii.append((a+base).ravel());jj.append((a+base+stride[axis]).ravel())
        vv.append((-count*volume*s/size**2).ravel())
    B=sp.coo_matrix((np.concatenate(vv),(np.concatenate(ii),np.concatenate(jj))),
                     shape=(V.size+4,V.size+4)).tocsr()
    B=B+B.T
    return V,B-sp.diags(B@np.ones(B.shape[0]))

def contact_matrix(V,n,w,z):
    # Both metal end grids are triangulated along the same low-low to high-high diagonal.
    P=np.vstack([np.eye(3),-np.ones((1,3))])
    D=P@(np.eye(3)+np.ones((3,3)))@P.T/(24*n**2)
    r=[];c=[];d=[];sizes=[]
    for e in range(4):
        face=V[0 if e<2 else -1,w:w+n+1,w:w+n+1]
        count=0
        for i in range(n):
            x=8*(i if e%2==0 else n-1-i)//n
            if x>=3:continue
            for j in range(n):
                y=8*j//n
                if not (x<2 or y<2, x<1 or 2<=y<5, 1<=y<5 or x==2 and y>=5, x>=1 and 2<=y<7)[e]:
                    continue
                f=face[i:i+2,j:j+2].ravel()
                for t in [[0,1,3],[0,2,3]]:
                    a=np.r_[f[t],V.size+e]
                    r.extend(np.repeat(a,4))
                    c.extend(np.tile(a,4))
                    d.extend(D.ravel()/z[e])
                count+=1
        sizes.append(count/n**2)
    assert np.array_equal(sizes,np.array([18,14,15,10])/64)
    return sp.coo_matrix((d,(r,c)),shape=(V.size+4,V.size+4)).tocsr()

def solve(n,case,variant):
    dz,h,w,s,z,ratio,factor=data(n,case,variant)
    V,B=assemble(dz,h,s)
    G=B+contact_matrix(V,n,w,z)
    del B
    # A bulk node near the middle of the core gives a well-conditioned gauge.
    pin=V[len(dz)//2,w+n//2,w+n//2]
    free=np.arange(G.shape[0])!=pin
    P=np.array([[1.,0.],[0.,1.],[-1.,0.],[0.,-1.]])
    J=np.zeros((G.shape[0],2),complex);J[-4:]=P
    F=splu(G[free,:][:,free].tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options={'SymmetricMode':True})
    U=np.zeros_like(J);U[free]=F.solve(J[free])
    Z=P.T@U[-4:]
    Y=Z[1,0]/(1+Z[1,1]/H)
    u=U[:,0]-U[:,1]*(Y/H)
    t=P.T@u[-4:]
    err=G@u-J[:,0];err[-4:]+=P[:,1]*(t[1]/H)
    residual=float(max(np.max(abs(err)),np.max(abs(G@U-J))))
    assert residual<2e-8 and abs(t[1]-Y)<1e-9 and abs(Z[0,1]-Z[1,0])<1e-7
    return [n,case,variant,ratio,factor,V.size,6*s.size,Z[1,0].real,Z[1,0].imag,Y.real,Y.imag,abs(Y),t[0].real,t[0].imag,residual]

def run():
    if not __debug__:raise RuntimeError('Assertions required')
    with (ROOT/'neck_p1.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('n,case,variant,width_fraction,rho_factor,nodes,tetrahedra,open_re,open_im,loaded_re,loaded_im,loaded_abs,compliance_re,compliance_im,residual'.split(','))
        for n in (8,16):
            for variant in ((0,1,2) if n==8 else (0,)):
                for case in (('intact','a','b','ab','severe','mild') if n==8 else ('intact','a','ab')):
                    row=solve(n,case,variant)
                    print(row,flush=True)
                    w.writerow(row);f.flush()
if __name__=='__main__':run()

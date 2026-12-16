"""Small uncondensed complex sparse check of independent 3D volume program."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import splu
import json
from volume import evaluate
N=12
M=8
D=.010/N
AREA=D**2
def full(damaged):
    # Uniform negative electrode starts after two Cu layers. Reverse positive indexing.
    b=1.05 if not damaged else .95
    a=.95 if not damaged else 1.05
    layers=[(11.7e-6,6e7,2),(85.2e-6,215,8),(85.2e-6,.0168,8),
            (12.e-6,.1363,4),(75.6e-6,.0665,8),(75.6e-6,.18,8),(16.3e-6,3e7,2)]
    R=np.arange(40*N*N).reshape(40,N,N)
    p=R.size
    ends=np.cumsum([0]+[n for _,_,n in layers])
    H=[t*b/n for t,_,n in layers]
    C=[s*a for _,s,_ in layers]
    rows=[];cols=[];values=[]
    def edge(x,y,g):
        x,y,g=np.broadcast_arrays(x,y,g)
        rows.extend(x.flat);cols.extend(y.flat);values.extend(g.ravel())
    for k in range(7):
        r=R[ends[k]:ends[k+1]]
        edge(r[1:],r[:-1],C[k]*AREA/H[k])
        edge(r[:,1:,:],r[:,:-1,:],C[k]*H[k])
        edge(r[:,:,1:],r[:,:,:-1],C[k]*H[k])
    x,y=np.indices((N,N))
    for i,res in [(0,2e-6/a),(2,0.),(3,0.),(5,1.5e-4/(1.2 if damaged else .8))]:
        t=ends[i+1]
        g=AREA/(H[i]/(2*C[i])+res+H[i+1]/(2*C[i+1]))
        if damaged and i==5:g=g*(x>=N//4)
        edge(R[t-1],R[t],g)
    for k,g in [(1,4.41e6),(4,4.167e7)]:
        edge(R[ends[k]:ends[k+1]],R[ends[k+1]:ends[k+2]],g*a*H[k]*AREA)
    masks=[(x<N//2)&(y<N//2),(x>=N//2)&(y>=N//2),
           (x>=N//2)&(y<N//2),(x<N//2)&(y>=N//2)]
    z=10**np.linspace(-5,-2,4)*np.exp(-1j*np.deg2rad(50 if damaged else 60)*np.array([1.,.7,.5,.9]))
    z=np.roll(z,2 if damaged else 0)
    for j,mask in enumerate(masks):
        i=0 if j<2 else -1
        edge(R[i][mask],p+j,AREA/(z[j]+H[i]/(2*C[i])))
    # Every collector unknown is an offset relative to its first vertex.
    # Assemble edge differences first so the huge collector terms cancel exactly.
    i=np.arange(len(rows))
    inc=coo_matrix((np.r_[np.ones(len(i)),-np.ones(len(i))],(np.r_[i,i],np.r_[rows,cols])),shape=(len(i),p+4)).tocsr()
    ii=list(range(p+4));jj=ii.copy();vv=[1.]*(p+4)
    for ids in [R[:2],R[-2:]]:
        for j in ids.ravel()[1:]:vv[j]=1.e-4
        ii.extend(ids.ravel()[1:]);jj.extend([ids.ravel()[0]]*(ids.size-1));vv.extend([1.]*(ids.size-1))
    transform=coo_matrix((vv,(ii,jj)),shape=(p+4,p+4)).tocsr()
    grad=inc@transform
    B=(grad.T@diags(values)@grad).tocsc()
    # Ground one external terminal to fix the constant gauge.
    keep=np.arange(p+3)
    bvec=np.zeros((p+3,2))
    bvec[p,0]=1
    bvec[p+2,0]=-1
    bvec[p+1,1]=1
    fact=splu(B[keep,:][:,keep])
    W=fact.solve(bvec.astype(complex))
    G=grad[:,keep]
    for _ in range(3):
        r=bvec-G.T@(np.array(values)[:,None]*(G@W))
        W+=fact.solve(r)
    return W[p+1,0],W[p,0]-W[p+2,0],abs(W[p+1,1])
out=[]
for name in ['intact','stripe']:
    coarse=full(name=='stripe')
    modal=evaluate(N,M,name,50 if name=='stripe' else 60)
    v=(modal['transfer_real']+1j*modal['transfer_imag'],modal['drive_real']+1j*modal['drive_imag'],modal['sense_abs'])
    err=max(abs(np.array(coarse)-v)/abs(np.array(v)))

    assert err<1.e-6
    out.append(dict(name=name,relative_discrepancy=err,real_transfer=coarse[0].real,reference=modal['transfer_real']))
print(out)
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')

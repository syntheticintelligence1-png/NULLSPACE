"""Independent 3D finite-volume test of the frozen-polarization laminate model.
Cell-centred fluxes throughout. Lateral DCT diagonalization is lossless for
the assembled uniform in-plane slabs. Actual mask coupling uses Krylov.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"): os.environ[key]="1"
from pathlib import Path
import numpy as np
from scipy.fft import dctn,idctn
from scipy.sparse.linalg import LinearOperator,gmres
import csv,time,json
HERE=Path(__file__).resolve().parent
SIDE=0.010
def slab(spec,bonds,n,ac,rx,tau):
    # SI current density basis. A dual-solid/ionic cell is represented by two vertices.
    cells=[];edges=[];c=[];h=[];last=None
    for thick,mats,layers,g in spec:
        ds=thick*tau/layers
        first=len(c)
        for z in range(layers):
            ii=len(c)
            for m,sig in enumerate(mats):
                c.append(sig*ac)
                h.append(ds)
                if z:edges.append((ii+m,ii+m-len(mats),sig*ac/ds))
            if g:edges.append((ii,ii+1,g*rx*ds))
        cells.append((first,ii+len(mats)-1))
    for j,rb in enumerate(bonds):
        u,v=cells[j][1],cells[j+1][0]
        edges.append((u,v,1/(h[u]/(2*c[u])+rb+h[v]/(2*c[v]))))
    N=len(h)
    # Eliminate internal z vertices by positive edge updates to avoid cancellation.
    # Diagonal leakage is the lateral term in each independent spatial mode.
    k=2*(1-np.cos(np.pi*np.arange(n)/n))/(SIDE/n)**2
    lam=k[None,:]+k[:,None]
    G=[{} for j in range(N)]
    leak=[lam*q*y for q,y in zip(c,h)]
    def put(i,j,a): G[i][j]=G[j][i]=G[i].get(j,0)+a
    for i,j,a in edges:put(i,j,a)
    for u in range(1,N-1):
        L=list(G[u])
        den=sum(G[u].values())+leak[u]
        for r,i in enumerate(L):
            t=G[i].pop(u)/den
            leak[i]+=t*leak[u]
            for j in L[r+1:]: put(i,j,t*G[u][j])
        G[u]={}
    a,b,y=leak[0],leak[-1],G[0][N-1]
    det=a*b+(a+b)*y
    # DC net-zero gauge, first cell grounded.
    det[0,0]=1
    P=np.array([[(b+y)/det,y/det],[y/det,(a+y)/det]])
    P[:,:,0,0]=[[0,0],[0,1/np.broadcast_to(y,lam.shape)[0,0]]]
    P[0,0]+=h[0]/(2*c[0]);P[1,1]+=h[-1]/(2*c[-1])
    return P,N

def maps(n,m,s,tx):
    # Independent dimensional coefficient list. Slice ordering left to right.
    copper = (11.7e-6,[6e7],m//4,0)
    negative = (85.2e-6,[215.0,.0168],m,4.41e6)
    sep = (12e-6,[.1363],m//2,0)
    positive = (75.6e-6,[.0665,.18],m,4.167e7)
    aluminium = (16.3e-6,[3e7],m//4,0)
    lower,nn=slab([copper,negative,sep,positive],[2e-6/s,0.,0.],n,s,s,tx)
    upper,nm=slab([aluminium],[],n,s,s,tx)
    P=np.zeros((3,3,n,n))
    P[0,0],P[1,1]=lower[0,0],upper[1,1]
    P[0,2]=P[2,0]=-lower[0,1]
    P[1,2]=P[2,1]=upper[0,1]
    P[2,2]=lower[1,1]+upper[0,0]
    return P,(nn+nm)*n*n

def evaluate(n,m,scenario,phase):
    t=time.perf_counter()
    k=['intact','edge','split','patchy','interior','mixed','stripe','square','twin','faint','quiet','twin8','reference'].index(scenario)
    s,tau=[(.95,1.05),(1.05,.95),(1.,1.),(1.05,.95),(1.,1.),(.95,1.05),(1.05,.95),(1.05,.95),(1.05,.95),(1.05,.95),(1.05,.95),(1.,1.),(1.,1.)][k]
    # Bond scale variation is independent from other coefficients in the paper.
    P,nodes=maps(n,m,s,tau)
    x,y=np.indices((n,n))
    if k==0:bond=np.ones_like(x,dtype=bool)
    elif k==1:bond=x<n//10
    elif k==2:bond=(x<n//24)|(x>=n-n//24)
    elif k==3:bond=((x//(n//40)+7*(y//(n//40)))%10)==1
    elif k==4:bond=(x>=3*n//8)&(x<5*n//8)&(y>=3*n//8)&(y<5*n//8)
    elif k==5:bond=y<n//2
    elif k==6:bond=x>=n//4
    elif k==7:bond=~((x>=n//5)&(x<n*3//4)&(y>=n//5)&(y<n*3//4))
    elif k==8:bond=~((x<n//4)&(y<n//4)|((x>=3*n//4)&(y>=3*n//4)))
    elif k==9:bond=~((x<n//20)&(y<n//20))
    elif k==11:bond=~((x<n//5)&(y<n//5)|((x>=4*n//5)&(y>=4*n//5)))
    else:bond=np.ones_like(x,dtype=bool)
    rb=1.5e-4/[.8,1.2,1.,1.2,1.,.8,1.2,1.2,1.2,1.2,1.2,1.,1.][k]
    z=10**np.linspace(-5,-2,4)*np.exp(-1j*np.deg2rad(phase)*np.array([1.,.7,.5,.9]))
    z=np.roll(z,k%4)
    if k>=11:z[:]=1e-5
    # Contact faces support two disjoint external pads each, area one quarter.
    masks=[(0,(x<n//2)&(y<n//2)),(0,(x>=n//2)&(y>=n//2)),
           (1,(x>=n//2)&(y<n//2)),(1,(x<n//2)&(y>=n//2)),(2,bond)]
    # x,y density normalized to unit mean. Divide voltage by area at output.
    f=np.zeros((3,n,n),complex);sense=np.zeros_like(f)
    Z=np.zeros_like(f)
    for (i,mask),zz,a,b in zip(masks,[*z,rb],[1,0,-1,0,1],[0,1,0,-1,1]):
        Z[i,mask]=zz
        f[i,mask]=a/np.mean(mask)
        sense[i,mask]=b/np.mean(mask)
    def project(w):
        a=np.zeros_like(w)
        for i,mask in masks:
            v=w[i,mask];a[i,mask]=v-v.mean()
        return a
    def act(w):
        q=dctn(w,axes=(-2,-1),norm='ortho')
        v=np.einsum("ijab,jab->iab",P,q)
        return idctn(v,axes=(-2,-1),norm='ortho')+Z*w
    scale=np.zeros_like(Z)
    mask=Z!=0
    scale[mask]=Z[mask]**(-.5)
    def op(d):
        d=d.reshape(f.shape)
        return (scale*project(act(scale*project(d)))+d-project(d)).ravel()
    N=f.size
    def test(u):
        rhs=-scale*project(act(u))
        hist=[]
        result,code=gmres(LinearOperator((N,N),matvec=op,dtype=complex),rhs.ravel(),
                      rtol=1.e-10,atol=1.e-14,restart=42,maxiter=40,
                      callback=hist.append,callback_type='pr_norm')
        assert code==0
        J=u+scale*project(result.reshape(f.shape))
        drops=act(J)
        power=np.vdot(J,drops)/(SIDE*n)**2
        res=np.max(abs(project(drops)))/SIDE**2
        assert res<1e-5 and np.max(abs(power-np.sum(u*drops)/(SIDE*n)**2))<1e-5
        return drops,power,res,len(hist)
    drops,power,res,it=test(f)
    ds,passive,res2,it2=test(sense)
    R=np.sum(sense*drops)/(SIDE*n)**2
    assert abs(R-np.sum(f*ds)/(SIDE*n)**2)<1e-6
    Y=1e-9*(1+1j*(k<11))
    loaded=R/(1+Y*passive)
    force=power-Y*loaded*R
    assert abs(force)<=2000 and abs(passive)<=10000 and abs(loaded)<=1500
    scale_collision=common=0.
    if k>=11:
        scale_collision=R.real/54.5-1e-9*passive.real
        assert .95<=scale_collision<=1.05 and abs(R.imag)<1e-10
        common=(R/(scale_collision+Y*passive)).real
        assert abs(common-54.5)<1e-10
    return dict(name=scenario,n=n,m=m,volumes=nodes,phase=phase,bond_fraction=bond.mean(),
                transfer_real=R.real,transfer_imag=R.imag,drive_real=power.real,
                drive_imag=power.imag,sense_abs=abs(passive),loaded_real=loaded.real,
                force_abs=abs(force),max_residual_ohm=max(res,res2),iterations=it+it2,collision_scale=scale_collision,matched=common,seconds=time.perf_counter()-t)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("checks required")
    rows=[]
    for n,m in [(40,16),(80,32),(120,48),(160,64)]:
        for j,name in enumerate(['intact','edge','split','patchy','interior','mixed','stripe','square','twin','faint','quiet','twin8','reference']):
            if name=='split' and n%24: continue
            r=evaluate(n,m,name,[60,23,17,38,52,45,50,25,19,62,43,0,0][j])
            print(name,n,r['transfer_real'],r['loaded_real'],r['max_residual_ohm'],flush=True)
            rows.append(r)
    with (HERE/'volume.csv').open('w',newline='') as file:
        w=csv.DictWriter(file,fieldnames=rows[0].keys())
        w.writeheader();w.writerows(rows)

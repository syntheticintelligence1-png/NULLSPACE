"""Independent monolithic 3D cell-balance cross-checks of DCT elimination.
The assembly includes all of the interior cell pressures in one complex sparse solve.
Tests compare the complete scattered pressure maps at both driven and receiving ends.
"""
from acoustic import problem,scatter,W,Z0
from cases import specimen,profile,occlusion
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
import json
from pathlib import Path

def monolithic(n,h,hz,stack,release,split,U,V):
    # Generate physical cell sequence at the same nominal discretization.
    layer=[];step=[];rho=[];loss=[];speed=[]
    for i,m in enumerate(stack):
        cnt=h*max(1,int(np.rint(m.dz/16.e-6)))
        layer.extend([i]*cnt);step.extend([m.dz/cnt]*cnt)
        rho.extend([m.rho]*cnt);loss.extend([m.loss]*cnt);speed.extend([m.c]*cnt)
    omega=2*np.pi*hz
    dz=np.array(step)
    spacing=W/n
    mass=omega*np.array(rho)*(1j+np.array(loss))
    comp=omega*(1j+np.array(loss))/(np.array(rho)*np.array(speed)**2)
    # Integrate each pressure cell's normal velocity including quadrature area.
    I=np.arange(len(layer)*n*n).reshape(len(layer),n,n)
    absorb=np.broadcast_to((dz*comp*spacing**2)[:,None,None],I.shape).copy()
    a=[];b=[];g=[]
    def stamp(lo,hi,c):
        a.append(lo.ravel())
        b.append(hi.ravel())
        g.append(np.broadcast_to(c,lo.shape).ravel())
    stamp(I[:,1:,:],I[:,:-1,:],(dz/mass)[:,None,None])
    stamp(I[:,:,1:],I[:,:,:-1],(dz/mass)[:,None,None])
    half=mass*dz*.5
    y=np.broadcast_to((spacing**2/(half[1:]+half[:-1]))[:,None,None],I[1:].shape).copy()
    if split is not None:
        j=layer.index(split)
        y[j-1][release]=0
        absorb[j-1][release]+=spacing**2/half[j-1]
        absorb[j][release]+=spacing**2/half[j]
    stamp(I[1:],I[:-1],y)
    rhs=np.zeros_like(absorb)
    # Robin boundaries. Integrate using the exact series half-cell on each side.
    for k,input_map in [(0,U),(-1,V)]:
        y0=spacing**2/(Z0+half[k])
        absorb[k]+=y0
        rhs[k]=2*input_map*y0
    la,lb,lg=map(np.concatenate,(a,b,g))
    rr=np.r_[la,lb,la,lb,I.ravel()]
    cc=np.r_[lb,la,la,lb,I.ravel()]
    val=np.r_[-lg,-lg,lg,lg,absorb.ravel()]
    K=coo_matrix((val,(rr,cc)),shape=(I.size,I.size)).tocsc()
    lu=splu(K,permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0)
    x=lu.solve(rhs.ravel())
    # Compute an unassembled residual from edge differences before one refinement.
    def residual():
        rem=rhs.ravel()-x*absorb.ravel()
        flux=lg*(x[la]-x[lb])
        np.add.at(rem,la,-flux)
        np.add.at(rem,lb,flux)
        return rem
    for j in range(2):
        x+=lu.solve(residual())
    err=np.max(abs(residual()))*Z0/spacing**2
    vv=np.stack([(2*inp-x.reshape(I.shape)[k])/(Z0+half[k]) for k,inp in [(0,U),(-1,V)]])
    surface=np.stack([U,V])-Z0*vv
    # Real inward acoustic power in SI, up to a factor of two for peak phasors.
    input_power=(np.sum(abs(np.stack([U,V]))**2)-np.sum(abs(surface)**2))*spacing**2/Z0
    lost=np.sum(abs(x)**2*absorb.ravel().real)+np.sum(abs(x[la]-x[lb])**2*lg.real)
    # Replace both end load terms by the actual incident-field half-cell losses.
    for side,k in enumerate([0,-1]):
        lost-=np.sum(abs(x.reshape(I.shape)[k])**2)*(spacing**2/(Z0+half[k])).real
        lost+=np.sum(abs(vv[side])**2)*half[k].real*spacing**2
    assert input_power>0 and lost>=0
    discrepancy=abs(lost-input_power)/input_power
    return surface,err,discrepancy

def check(hz=350000):
    if not __debug__:raise RuntimeError("Assertions required")
    rows=[]
    for n,h,scenario,mask,variant in [
        (10,1,'facial',0,0),(10,2,'facial',2,2),(10,1,'facial',15,1),
        (10,1,'aperture',4,0),(10,1,'twin',1,0),(10,1,'twin',8,0)]:
        media,split=specimen(mask,variant,scenario)
        R=occlusion(n) if split is not None else None
        U=profile(n,0,0,variant,scenario)
        V=(.1+.3j)*profile(n,1,1,variant,scenario)
        left,right,info=scatter(problem(media,n,h,hz,interface=split),U,V,R)
        sol,err,defect=monolithic(n,h,hz,media,R,split,U,V)
        delta=np.max(abs(np.stack([left,right])-sol))
        row=dict(n=n,refine=h,scenario=scenario,mask=mask,variant=variant,hz=hz,
                 cells=info['cells'],max_delta=delta,cell_balance=err,energy_discrepancy=defect)
        print(row,flush=True)
        assert delta<1e-7 and defect<1e-8 and err<1e-7
        rows.append(row)
    (Path(__file__).resolve().parent/f'check_{hz}.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':check()


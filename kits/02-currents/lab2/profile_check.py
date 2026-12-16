"""Two local checks for h-dependent contacts at fixed Galerkin order."""
from drift import evaluate, designs
from generic import layout
from invert import *
from trials import MID, EPS
from pathlib import Path


def contraction(h,D,p):
    # In the mean-removed full array, A sends a diagonal to its two columns.
    n=len(D)
    P=np.eye(n)-1/n
    A=(P[:,:,None]*D[None,:,:]).transpose(0,2,1).reshape(D.size,-1)
    T=np.linalg.pinv(A)
    _,J=jac_data(h,D,p)
    B=h.B
    G=p[5]*h.G[:B,:B]
    dd=[]
    for z in p[6:]:
        # Isolated disk with prescribed unit total. Its response derivative
        # is the squared norm of the minimizing coefficients divided by area.
        u=np.linalg.solve(G[1:,1:]+np.eye(B-1)*(z/h.area),-G[1:,0])
        dd.append((1+u@u)/h.area)
    de=J[:,6:]/np.array(dd)-A
    return np.linalg.norm(T@de,ord=2)


def main():
    sites,Ds=designs()
    D=Ds['disjoint']
    p=next(sample_params(D))
    centers,D2=layout()
    q=next(sample_params(D2))
    out=['Radius-dependent contacts. Fixed intermediate spectral orders.',
         'Drift discrepancy for disjoint drives and z1=1.5h, z2=1.5h(1 +/- 0.1).',
         'Profile contraction derivative norm for 25 disks, generic currents, z_i / h fixed.',
         'h             drift discrep.    profile norm       drift slope    profile slope']
    last=None
    for eps in EPS/2**np.arange(9):
        h=Halfspace(*MID,eps,sites,azshift=.2)
        z1=np.full(len(D),1.5*eps)
        z2=z1*(1+.1*np.random.default_rng(232).choice([-1,1],len(D)))
        zs=np.where(D[:,0]!=0,z1,z2)
        dval=abs(evaluate(h,p,D,z1,z2,zs)).max()
        hp=Halfspace(*MID,eps,centers,azshift=.2)
        u=q.copy();u[6:]*=eps/EPS
        cval=contraction(hp,D2,u)
        val=np.array([dval,cval])
        slopes='' if last is None else '        %8.5f      %8.5f'%tuple(np.log2(last/val))
        out.append('%10.8f   %.6e     %.6e'%(eps,*val)+slopes)
        last=val
    result='\n'.join(out)+'\n'
    Path('profile_check.txt').write_text(result)
    print(result)


if __name__=='__main__':main()

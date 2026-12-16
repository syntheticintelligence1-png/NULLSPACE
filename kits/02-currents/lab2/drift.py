"""Contact changes between drives, varying the disk radius.

Compute changes by the exact Galerkin cross-energy identity to avoid
subtracting large nearly equal voltages. The projected diagnostic for
dense drives removes arbitrary shared diagonal voltage changes.
"""
from stress import designs
from generic import diagonal_projector
from trials import MID
from invert import *
from pathlib import Path


def evaluate(h,p,D,z1,z2,zstar):
    M,B=h.M,h.B
    def modes(z):
        q=p.copy()
        q[6:]=z
        Z,F=h.forward(q,return_flux=True)
        return F.reshape(M,B,M-1),Z
    A,ZA=modes(zstar)
    Pi=h.W@h.W.T
    diff=[]
    for k,z in enumerate((z1,z2)):
        F,Z=modes(z)
        d=D[:,k]
        x=h.W.T@d
        delta=(z-zstar)/h.area
        # Constant terms are evaluated with the specified total currents,
        # so d_j is exactly zero at the passive pads.
        linear=Pi@(delta*d)
        high=np.einsum('iab,ia,i->b',F[:,1:,:],A[:,1:,:]@x,delta)
        a=linear+h.W@high
        direct=h.W@((Z-ZA)@x)
        assert abs(direct-a).max()<2.e-11*max(1,abs(Z@x).max())
        diff.append(a)
    return np.column_stack(diff)


def main():
    sites,Ds=designs()
    D=Ds['disjoint']
    dense=Ds['dense']
    Q=diagonal_projector(dense)
    p=next(sample_params(D))
    z1=np.full(len(D),.08)
    z2=z1*(1+.1*np.random.default_rng(232).choice([-1,1],len(D)))
    zs=np.where(D[:,0]!=0,z1,z2)
    out=['One sphere, 20 disks, z=0.08 on drive 1 and +10% or -10% on drive 2.',
         'Disjoint = max voltage discrepancy against one static contact vector equal to the active value on each pad.',
         'Dense = max voltage discrepancy from first-contact vector, projected off all shared diagonal effects.',
         'h              disjoint        dense         disjoint slope    dense slope']
    last=None
    for eps in .07/2**np.arange(11):
        h=Halfspace(*MID,eps,sites,azshift=.2)
        val=np.array([abs(evaluate(h,p,D,z1,z2,zs)).max(),
                      abs(Q@evaluate(h,p,dense,z1,z2,z1).ravel()).max()])
        slopes='' if last is None else '       %8.5f      %8.5f'%tuple(np.log2(last/val))
        out.append('%10.8f   %.6e   %.6e'%(eps,*val)+slopes)
        last=val
    result='\n'.join(out)+'\n'
    Path('drift.txt').write_text(result)
    print(result)


if __name__=='__main__':main()

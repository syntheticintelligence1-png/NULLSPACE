"""Oracle passive-mode suppression with unknown contacts, two passive sites."""
from invert import *
from model import pi,cho_factor,cho_solve,pole_labels,harmonics
from trials import EPS,MID
from pathlib import Path


def basis_kernel(mod,p):
    V=mod.sample(p[:4])
    block=mod.scattering(*p[2:5])[0]
    return p[5]*(mod.G+V.T@block@V/pi)


def radial_fourth(mod,p,passive,active):
    # The 2-D bi-Laplacian of the planar potential equals its fourth
    # normal derivative. This stable row avoids cancellations at small h.
    center=mod.centers[passive]
    xy=mod.nodes[active]
    r2=((center[:,None,None,:]-xy[None,:,:,:])**2).sum(axis=-1)
    empty=(r2**(-2.5))@mod.X[0]*(9/(2*pi))
    if p is None:return empty
    x,y,d,R,kappa,b=p[:6]
    labels=pole_labels(mod.L+4)
    V=harmonics(center[:,0]-x,center[:,1]-y,-d,R,mod.L+4)
    row=[]
    for m,t,l in mod.poles:
        factor=np.sqrt(np.prod([(l+j)**2-m*m for j in (1,2,3,4)]))/R**4
        row.append(V[labels.index((m,t,l+4))]*factor)
    val=mod.sample(p[:4])[:,mod.const[active]]
    S=mod.scattering(d,R,kappa)[0]
    return b*(empty+np.array(row).T@S@val/pi)


def passive_constraints(mod,G,passive,active,p):
    # Orthogonality to the two linear modes, radial quadratic and fourth
    # normal derivative on each passive disk. The source density is uniform per pad.
    modes=[i for i,(n,m,t) in enumerate(mod.labels) if n==1 or (n==2 and m==0)]
    idx=[mod.B*j+i for j in passive for i in modes]
    A=G[np.ix_(idx,mod.const[active])]
    A=np.vstack([np.ones(len(active)),A,radial_fourth(mod,p,passive,active)])
    A/=np.linalg.norm(A,axis=1)[:,None]
    assert np.linalg.matrix_rank(A)==9
    return A


def patterns(mod,G,passive,p):
    active=np.array([i for i in range(mod.M) if i not in passive])
    target=np.random.default_rng(41027).normal(size=len(active))
    P=np.zeros((mod.M,3))
    As=[np.ones((1,len(active))),passive_constraints(mod,mod.G,passive,active,None),
        passive_constraints(mod,G,passive,active,p)]
    for col,A in enumerate(As):
        Q=np.linalg.qr(A.T)[0]
        d=target-Q@(Q.T@target)
        P[active,col]=d/abs(d).sum()
        assert max(abs(A@P[active,col]))<2e-15
    return P


def exact_flux(mod,G,z,D):
    # Directly enforce D so the two prescribed zeros are exact. Avoid
    # multiplying by a floating projection onto the balanced subspace.
    mat=G.copy()
    mat.flat[::len(mat)+1]+=np.repeat(z/mod.area,mod.B)
    F=np.zeros((len(mat),D.shape[1]))
    F[mod.const]=D
    H=mod.hidden
    factor=cho_factor(mat[np.ix_(H,H)],lower=True,check_finite=False)
    F[H]=cho_solve(factor,-mat[np.ix_(H,mod.const)]@D,check_finite=False)
    return F,mat[mod.const]@F


def evaluate_case(mod,p,G,P,passive,z):
    test=np.zeros(mod.M)
    test[passive]=[1.,-1.]
    alt=z.copy()
    alt[passive]*=[1.1,.9]
    drive=np.column_stack([P,test])
    F,Y=exact_flux(mod,G,z,drive)
    T,Yalt=exact_flux(mod,G,alt,drive)
    # Exact cross-energy identity. Only these two disks change and the
    # constant component of F on each of the two disks is exactly zero.
    diff=T[:,-1]@(np.repeat((alt-z)/mod.area,mod.B)[:,None]*F[:,:3])
    direct=test@(Yalt-Y)[:,:3]
    assert np.max(abs(diff-direct))<1.e-13
    # Diagnostic only, with the selected drives held fixed across bodies.
    _,Y0=exact_flux(mod,p[5]*mod.G,z,P)
    signal=test@(Y[:,:3]-Y0)
    return abs(diff),abs(signal)


def main():
    sites,D=experiment()
    p=next(sample_params(D))
    passive=np.array([6,13])
    lines=['True-body disk-mode oracle, no pilot. One sphere, 20 disks, passive pair (6,13).',
           'Base z_i of 0.08 or 1.5h. Change only z6 to 1.1 z6 and z13 to 0.9 z13.',
           'Absolute change of U6-U13 by exact stationary cross energy, and halving slopes.',
           'Drives share a random target. Fixed balances it. Empty and oracle additionally',
           'suppress two linear modes, a radial quadratic mode and a bi-Laplacian on each passive site.',
           'Empty uses the homogeneous kernel. Oracle uses the true kernel. Heterogeneous factors seeded at 511.',
           'Signal = absolute difference against a homogeneous body with same currents and contacts.']
    rand=np.exp(np.random.default_rng(511).uniform(-1.,1.,len(sites)))
    for name,factors in [('fixed contacts',rand),('contacts proportional to h',rand),
                         ('fixed contacts',1.),('contacts proportional to h',1.)]:
        lines.extend([name+(' heterogeneous' if np.ndim(factors) else ' equal'),'h           fixed        empty        oracle       slopes (same ordering)       oracle_signal'])
        last=None
        for eps in EPS/2**np.arange(7):
            mod=Halfspace(*MID,eps,sites,azshift=.2)
            G=basis_kernel(mod,p)
            P=patterns(mod,G,passive,p)
            z=factors*np.full(len(D),.08 if name=='fixed contacts' else 1.5*eps)
            diff,signal=evaluate_case(mod,p,G,P,passive,z)
            slope=' '*28 if last is None else ''.join('%9.4f'%v for v in np.log2(last/diff))+' '
            lines.append('%10.8f '%eps+''.join('%.5e  '%v for v in diff)+slope+'  %.5e'%signal[2])
            last=diff
    result='\n'.join(lines)+'\n'
    Path('oracle.txt').write_text(result)
    print(result)


if __name__=='__main__':main()

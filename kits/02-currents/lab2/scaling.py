"""Two numerical probes of local information. No external data or geometry optimization.

The only Newton solves below vary contact resistivities with the alternate
sphere held fixed. The singular values are local diagnostics, not global gaps.
"""
from generic import layout
from trials import MID, EPS
from invert import *
from pathlib import Path


def centered_block(h,D,p):
    V,J=jac_data(h,D,p)
    return V,J.reshape(h.M,D.shape[1],-1)


def matched_contacts(h,D,p,shift):
    # Move the sphere center along x while holding b, R, kappa fixed.
    # Fit all nuisance contacts to just column 1 by Gauss-Newton.
    V=observed(h,D,p)
    q=p.copy()
    q[0]+=shift
    for it in range(24):
        U,J=centered_block(h,D,q)
        residual=h.W.T@(V-U)[:,0]
        if np.linalg.norm(residual)<1.e-13:
            break
        grad=h.W.T@J[:,0,6:]
        dz=np.linalg.lstsq(grad,residual,rcond=None)[0]
        for l in range(18):
            trial=q.copy()
            trial[6:]+=dz*2.**(-l)
            if np.min(trial[6:])<.005 or np.max(trial[6:])>.5:
                continue
            err=h.W.T@(V-observed(h,D,trial))[:,0]
            if np.linalg.norm(err)<np.linalg.norm(residual):
                q=trial
                break
        else:
            break
    difference=abs(observed(h,D,q)-V)
    return it, np.max(abs(q[6:]-p[6:])),difference[:,0].max(),difference[:,1].max()


def main():
    lines=[]
    def show(s):
        print(s,flush=True)
        lines.append(s)
    sites,D=layout()
    h=Halfspace(*MID,EPS,sites,azshift=.2)
    z=np.geomspace(.005,.5,h.M)
    np.random.default_rng(8871).shuffle(z)
    p=np.r_[.072,-.114,.402,.18,.37,1.04,z]
    show('25 disks, two dense current patterns. Local derivative in (x,y,d,log R,kappa).')
    show('Projecting off derivative columns for 25 contacts and b at each radius.')
    show('R             s1          s2          s3          s4          s5      rates from successive halving')
    prior=None
    for R in (.18,.09,.045,.0225,.01125,.005625,.0028125):
        q=p.copy();q[3]=R
        Y,J=jac_data(h,D,q)
        J[:,3]*=R
        A=J[:,5:]
        Q=np.linalg.qr(A)[0]
        B=J[:,:5]-Q@(Q.T@J[:,:5])
        sv=np.linalg.svd(B,compute_uv=False)
        slope='' if prior is None else '  '+' '.join('%6.3f'%x for x in np.log2(prior/sv))
        show('%9.7f  '%R+' '.join('%10.3e'%x for x in sv)+slope)
        prior=sv
    show(' ')
    show('Fit contacts after translating the center of a sphere by dx for drive 1 alone.')
    show('Restored sphere radius 0.18. Contacts before shift all equal 0.04. Allowed [0.005,0.5].')
    show('Drive 2 stays fixed at the second generic pattern and is held out of the fit.')
    p[6:]=.04
    for kind in ['generic','two active pads']:
        D2=D.copy()
        if kind=='two active pads':
            D2[:,0]=0.
            D2[[0,-1],0]=(.5,-.5)
        V,J=centered_block(h,D2,p)
        s=np.linalg.svd(h.W.T@J[:,0,6:],compute_uv=False)
        show('%s. Contact Jacobian extreme singular values %.4e %.4e'%(kind,s[0],s[-1]))
        show('   dx          iterations  max|delta z|    drive 1 error    drive 2 error')
        for shift in [1.e-5,1.e-4,1.e-3,1.e-2]:
            result=matched_contacts(h,D2,p,shift)
            show('%9.2e      %3d       %.5e      %.5e      %.5e'%((shift,)+result))
    Path('scaling.txt').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':
    main()

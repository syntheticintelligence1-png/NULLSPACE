"""Data-derived pilot for suppressing sensitivity of a passive pad pair."""
from oracle import *


def passive_reading(Y,D):
    # A separate zero-mean gauge on each undriven group. Y may have any
    # constant offset per column, since no driven-pad voltage is retained.
    return disjoint(Y,D)


def pilot_estimate(mod,G,z,design):
    # The experiment supplies the two centered passive readout groups.
    if np.ndim(z)==1:
        _,Y=exact_flux(mod,G,z,design)
    else:
        Y=np.column_stack([exact_flux(mod,G,w,v[:,None])[1] for w,v in zip(z,design.T)])
    return pilot_fit(mod,Y,design)


def pilot_fit(mod,Y,design):
    y=passive_reading(Y,design)
    # A constant-only disk model accounts for disk averaging but fits no
    # contacts and never receives a measurement on a driven pad.
    uni=Halfspace(0,9,6,20,mod.eps,mod.centers,azshift=.2)
    nominal=passive_reading(uni.G@design,design)
    b=np.clip(nominal@y/(nominal@nominal),.61,1.69)
    def loss(q):
        # With no hidden flux modes any contact term is diagonal, so its
        # contribution to passive responses vanishes identically.
        return 1.e5*(passive_reading(basis_kernel(uni,q)@design,design)-y)
    fits=[]
    for low,high,k in [(.11,.92,.42),(1.08,5.,2.5)]:
        lo=[-.28,-.28,.303,.125,low,.60]
        hi=[.28,.28,.555,.258,high,1.7]
        fit=least_squares(loss,[0.,0.,.40,.19,k,b],bounds=(lo,hi),max_nfev=120,
                          x_scale='jac',gtol=1.e-12,xtol=1.e-12,ftol=1.e-12)
        fits.append(fit)
    return min(fits,key=lambda f:f.cost)


def main():
    sites,D=experiment()
    p=next(sample_params(D))
    passive=np.array([6,13])
    factors=np.exp(np.random.default_rng(511).uniform(-1.,1.,len(sites)))
    lines=['Two disjoint pilot drives, one nominally corrected third drive with 18 active sites.',
           'Pilot inverse uses only passive-group differences with disk averaging and unknown sphere sign.',
           'Drift changes passive z6 and z13 only on drive 3. No voltage noise. Heterogeneity seed 511.',
           'Error = norm of raw six-coordinate pilot error. Drive gap = l1 distance from true oracle.',
           'Discrepancy = absolute U6-U13 change from passive contact drift, signal against homogeneous body.']
    for name in ('fixed contacts','contacts proportional to h'):
        lines.extend([name,'h            pilot_error    drive_gap    discrepancy   slopes (same ordering)      signal       nfev status'])
        last=None
        for eps in EPS/2**np.arange(7):
            mod=Halfspace(*MID,eps,sites,azshift=.2)
            G=basis_kernel(mod,p)
            z=factors*(.08 if name=='fixed contacts' else 1.5*eps)
            estimate=pilot_estimate(mod,G,z,D)
            Gfit=basis_kernel(mod,estimate.x)
            P=patterns(mod,Gfit,passive,estimate.x)
            ideal=patterns(mod,G,passive,p)[:,2]
            diff,signal=evaluate_case(mod,p,G,P,passive,z)
            values=np.array([np.linalg.norm(estimate.x-p[:6]),np.linalg.norm(P[:,2]-ideal,1),diff[2]])
            slope=' '*28 if last is None else ''.join('%9.4f'%v for v in np.log2(last/values))+' '
            lines.append('%10.8f '%eps+''.join('%.5e  '%v for v in values)+slope+
                         '  %.5e  %4d  %d'%(signal[2],estimate.nfev,estimate.status))
            last=values
    result='\n'.join(lines)+'\n'
    Path('adaptive.txt').write_text(result)
    print(result)


if __name__=='__main__':main()

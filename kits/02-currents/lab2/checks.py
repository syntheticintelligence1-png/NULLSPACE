"""Cross-checks of kernel normalization, omitted modes, and differential formulas."""
from generic import layout, diagonal_projector
from two import *
from trials import FINE,MID,COARSE,EPS
from model import disk_basis, homogeneous
from pathlib import Path
from scipy.spatial.distance import cdist
import scipy,sys


def boundary_check(h,p,D):
    # Independently evaluate total incident fields at check points on one
    # sphere. Include sources over all electrodes and the mirror sphere.
    x,y,d,R,k,b=p[:6]
    Z,F=h.forward(p,return_flux=True)
    Q=F@(h.W.T@D)
    V=h.sample(p[:4])
    A,T,_=h.scattering(d,R,k)
    scale=1/(2*pi)
    Dsc=A@(V@Q)*scale
    H=V@Q*scale+T@Dsc
    incident=np.random.default_rng(403).normal(size=(48,3))
    omega=incident/np.linalg.norm(incident,axis=1,keepdims=True)
    # The basis uses the normalized solid harmonics at radius one.
    basis=harmonics(*omega.T,1.,h.L).T
    scattered=basis@Dsc/np.sqrt(R)
    deriv_out=basis@(-(h.deg[:,None]+1)*Dsc)/np.sqrt(R)
    interior=basis@(Dsc+H)/np.sqrt(R)
    deriv_in=basis@(h.deg[:,None]*(Dsc+H))/np.sqrt(R)
    xy=h.nodes.reshape(-1,2)
    nodes=np.column_stack([xy,np.zeros(len(xy))])
    flux=(h.X.T@Q.reshape(h.M,h.B,-1)).reshape(len(nodes),-1)
    # Integrated source current must agree on each disk with the command.
    assert np.max(abs(flux.reshape(h.M,-1,D.shape[1]).sum(axis=1)-D))<1.e-12
    parity=np.array([(-1.)**(l+m) for m,t,l in h.poles])
    def outside(r):
        pts=np.array([x,y,d])+r*omega
        direct=scale*(1/cdist(pts,nodes))@flux
        image=harmonics(*(pts-[x,y,-d]).T,R,h.L).T@(parity[:,None]*Dsc)
        return direct+image
    # Mean-value property gives the degree-zero interior coefficient.
    constant=outside(0.)
    dr=R*1.e-5
    regular=outside(R)
    normal=(outside(R+dr)-outside(R-dr))*(R/(2*dr))
    value_error=np.max(abs(regular+scattered-constant-interior))
    flux_error=np.max(abs(normal+deriv_out-k*deriv_in))
    return value_error,flux_error


def interface_cem(h,p,D,extra=2):
    # Independent overtesting. Embed the solved coefficients into a higher
    # disk basis, change both quadratures and test all hidden modes.
    order=max(x[0] for x in h.labels)
    order+=extra
    test=Halfspace(order,h.L+2,nr=order//2+4,nt=2*order+9,
                   eps=h.eps,centers=h.centers,azshift=.7)
    Y,F=h.forward(p,return_flux=True)
    currents=F@(h.W.T@D)
    ext=np.zeros((h.M,test.B,D.shape[1]))
    ext[:,:h.B,:]=currents.reshape(h.M,h.B,-1)
    v=ext.reshape(h.M*test.B,-1)
    V=test.sample(p[:4])
    A,_,_=test.scattering(*p[2:5])
    y=p[5]*(test.G@v+V.T@(A@(V@v))/pi)
    y=y.reshape(ext.shape)+ext*p[6:,None,None]/test.area
    return np.max(abs(y[:,1:h.B])),np.max(abs(y[:,h.B:]))


def run():
    lines=[]
    def show(*args):
        s=' '.join(map(str,args));print(s,flush=True);lines.append(s)
    show('Python',sys.version.split()[0],'NumPy',np.__version__,'SciPy',scipy.__version__)
    sites,D=experiment()
    p=next(sample_params(D))
    show('Single-ball validation point',p[:6])
    show('same-disk mean interaction times radius, exact 8/(3*pi^2):',8/(3*pi**2))
    # Constant-current disk energy by direct radial integration. The potential
    # at distance r is proportional to the integral of ray lengths in angle.
    from scipy.integrate import quad
    from scipy.special import ellipe
    energy=quad(lambda s:2*ellipe(s)/pi**2,0,1,epsabs=1.e-13,epsrel=1.e-13)[0]
    assert abs(energy-8/(3*pi**2))<1.e-12
    show('Independent ray-length integral:',energy)
    show('Fixed disk order 6. Sphere transmission residuals on 48 extra points')
    show('L    max potential jump   max R-scaled normal-current jump')
    for L in (3,5,7,9,11,13,16,20):
        h=Halfspace(6,L,7,22,EPS,sites)
        a,b=boundary_check(h,p,D)
        show('%2d     %.6e           %.6e'%(L,a,b))
    show('Fixed L=13, disk refinement. Driven = all centered voltages, cross = centered undriven voltages.')
    show('n    max change all   max change cross   CEM retained-mode residual   first omitted modes')
    old=None
    for order in [2,4,6,8,10,12,14]:
        h=Halfspace(order,13,order//2+4,2*order+8,EPS,sites,azshift=.55)
        Y=observed(h,D,p)
        a,b=interface_cem(h,p,D)
        if old is None: dif=dc=np.nan
        else:
            dif=abs(old-Y).max()
            dc=abs(disjoint(old-Y,D)).max()
        show('%2d      %.6e      %.6e             %.6e             %.6e'%(order,dif,dc,a,b))
        old=Y
    sites,D=layout()
    p=test_parameters(len(D))
    show('Two-ball validation point',p[:11])
    h=Pair(*MID,EPS,sites)
    Y,J=jac_data(h,D,p)
    exact=h.trans*(p[3]/(2*p[2]))**h.tpow
    projected=h.translation(np.array([0.,0.,2*p[2]]),p[3],p[3],True)
    mirror=np.max(abs(exact-projected))
    sym=np.max(abs(h.cross(p[:5],p[5:10])-h.cross(p[5:10],p[:5]).T))
    assert mirror<1.e-8 and sym<1.e-8
    show('Mirror translation quadrature vs analytical coefficients %.6e'%mirror)
    show('Direct plus mirror translation reciprocity discrepancy %.6e'%sym)
    errs=[];rich=[]
    for i in range(len(p)):
        e=np.eye(len(p))[i]*1.e-5
        plus=observed(h,D,p+e)
        minus=observed(h,D,p-e)
        coarse=(plus-minus).ravel()/(2.e-5)
        errs.append(abs(coarse-J[:,i]).max())
        fine=(observed(h,D,p+e/2)-observed(h,D,p-e/2)).ravel()/1.e-5
        rich.append(abs((4*fine-coarse)/3-J[:,i]).max())
    show('Jacobian, max entry difference vs centered finite differences %.6e'%max(errs))
    show('Jacobian after second- to fourth-order extrapolation %.6e'%max(rich))
    assert max(rich)<2.e-7
    show('Two-ball / 25 disks. Changes relative to highest order in table.')
    show('N  L     all centered max       after projecting diagonal effects')
    ref=Pair(14,16,11,36,EPS,sites,azshift=.39)
    Yref=observed(ref,D,p)
    Q=diagonal_projector(D)
    for spec,a in [(COARSE,.2),(MID,.2),((8,11,7,24),.2),(FINE,.55)]:
        h=Pair(*spec,EPS,sites,azshift=a)
        diff=observed(h,D,p)-Yref
        show('%2d %2d       %.6e               %.6e'%(spec[0],spec[1],abs(diff).max(),
                                                      abs(Q@diff.ravel()).max()))
    Path('checks.txt').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':
    run()

"""Two disjoint pilot drives and six adaptive drives with changing contacts."""
from adaptive import *
from scipy.linalg import qr
from itertools import combinations
from multiprocessing import Pool
import os,csv


def design_rows(mod,theta):
    # Compute oracle-style passive constraints at the pilot estimate.
    G=basis_kernel(mod,theta)
    homogeneous=Halfspace(0,9,6,20,mod.eps,mod.centers,azshift=.2)
    _,J=homogeneous.forward(np.r_[theta,np.full(mod.M,.1)],True)
    J=mod.W@J[:6]@mod.W.T
    cand=[];rows=[]
    rng=np.random.default_rng(653169)
    # Candidate receiver pairs. For each, project 1200 random currents
    # and take one that avoids tiny currents at the 18 active sites.
    for pair in combinations([1,4,5,6,8,9,10,11,13,14,15,18],2):
        passive=np.array(pair)
        active=np.array([k for k in range(mod.M) if k not in pair])
        C=passive_constraints(mod,G,passive,active,theta)
        Q=np.linalg.qr(C.T)[0]
        target=rng.normal(size=(18,1200))
        patterns=target-Q@(Q.T@target)
        patterns/=abs(patterns).sum(0)
        d=np.zeros(20)
        d[active]=patterns[:,np.argmax(abs(patterns).min(0))]
        a,b=pair
        rows.append((J[:,a]-J[:,b])@d)
        cand.append((d,passive,active))
    R=np.array(rows)
    order=qr((R/np.linalg.norm(R,axis=0)).T,pivoting=True,mode='economic')[2][:6]
    return [cand[i] for i in order],np.linalg.cond(R[order])


def readout(mod,G,z,d,passive,active):
    _,Y=exact_flux(mod,G,z,d[:,None])
    a,b=passive
    return np.r_[Y[a,0]-Y[b,0],Y[active,0]-Y[b,0]]


def initialize(mod,theta,design,readings,scale):
    g=basis_kernel(mod,theta)
    diag=g[np.ix_(mod.const,mod.const)]
    z=[]
    for (d,passive,active),y in zip(design,readings):
        v=diag@d
        delta=y[1:]-(v[active]-v[passive[1]])
        z.append(np.clip(delta*mod.area/d[active],.12*scale,5.*scale))
    return np.r_[theta,np.concatenate(z)]


def equations(mod,q,design,readings,scale,jac=True):
    theta=q[:6]
    G=basis_kernel(mod,theta)
    E=np.zeros((6,19))
    J=np.zeros((6,19,len(q)))
    for i,((d,passive,active),y) in enumerate(zip(design,readings)):
        idx=slice(6+18*i,6+18*(i+1))
        z=np.full(mod.M,scale)
        z[active]=q[idx]
        E[i]=readout(mod,G,z,d,passive,active)-y
        if jac:
            _,K=mod.forward(np.r_[theta,z],True)
            # Derivative columns projected onto direct voltage differences.
            H=mod.W@(K@(mod.W.T@d)).T
            H=H[np.r_[passive[0],active]]-H[passive[1]]
            J[i,:,:6]=H[:,:6]
            J[i,:,idx]=H[:,6+active]
    return E.ravel(),J.reshape(-1,len(q))


def solve(mod,theta,design,readings,scale):
    q=initialize(mod,theta,design,readings,scale)
    weights=np.tile(np.r_[1.,np.full(18,mod.area)],6)
    for n in range(12):
        E,J=equations(mod,q,design,readings,scale)
        step=np.linalg.solve(J,-E)
        if np.linalg.norm(step[:6])<1.e-12 and max(abs(step[6:]))<1.e-13:break
        alpha=1.
        for it in range(12):
            nx=q+alpha*step
            if nx[2]>nx[3]>.03 and min(nx[4:])>0 and nx[5]<5:
                trial,_=equations(mod,nx,design,readings,scale,jac=False)
                if np.linalg.norm(weights*trial)<np.linalg.norm(weights*E):
                    q=nx
                    break
            alpha*=.5
        else:break
    E,J=equations(mod,q,design,readings,scale)
    # Eliminate all active contacts to expose the 6 x 6 fitted body problem.
    mask=np.arange(114)%19==0
    prof=J[mask,:6]-J[mask,6:]@np.linalg.solve(J[~mask,6:],J[~mask,:6])
    return q,n+1,np.linalg.cond(prof),np.max(abs(E[mask])),np.max(abs(E[~mask]))


def case(item):
    name,j=item
    sites,D=experiment()
    p=next(sample_params(D))
    eps=EPS/2**j
    mod=Halfspace(*MID,eps,sites,azshift=.2)
    G=basis_kernel(mod,p)
    scale=.08 if name=='fixed' else 1.5*eps
    contacts=scale*np.exp(np.random.default_rng(848331).uniform(-1.,1.,(8,20)))
    pilot=pilot_estimate(mod,G,contacts[:2],D)
    design,cond=design_rows(mod,pilot.x)
    observations=[readout(mod,G,z,*pattern) for z,pattern in zip(contacts[2:],design)]
    q,n,k,pe,ae=solve(mod,pilot.x,design,observations,scale)
    trueactive=np.concatenate([z[A] for z,(_,_,A) in zip(contacts[2:],design)])
    entries=dict(regime=name,level=j,h=eps,pilot_error=np.linalg.norm(pilot.x-p[:6]),
                 corrected_error=np.linalg.norm(q[:6]-p[:6]),contact_max=max(abs(q[6:]/trueactive-1)),
                 design_cond=cond,prof_cond=k,steps=n,passive_resid=pe,active_resid=ae,
                 pairs=' '.join('%d-%d'%tuple(r) for d,r,A in design),
                 min_current=min(min(abs(d[A])) for d,r,A in design))
    for i,label in enumerate(['x','y','d','R','kappa','b']):
        entries[label]=p[i]
        entries[label+'_pilot']=pilot.x[i]
        entries[label+'_fit']=q[i]
    return entries


def report(rows):
    lines=['Two pilot and six adaptive drives in one static sphere. All 20 contacts resampled each drive.',
           'Same MID truth and inverse. No noise. Body error = Euclidean norm in raw 6 coordinates.',
           'Pilot fit omits contact effects. Joint Newton fit has 6 body + 108 active contact unknowns.',
           'Passive contacts held at nominal regime scale in the fit. True and fitted values differ.',
           'regime        h          pilot       corrected      slopes (pilot,fit)   worst zrel    prof_cond steps']
    last=None
    for r in rows:
        vals=np.array([r['pilot_error'],r['corrected_error']])
        slope=' '*19 if r['level']==0 else '%9.4f %9.4f'%tuple(np.log2(last/vals))
        last=vals
        lines.append('%-8s  %10.8f  %.5e  %.5e  %s   %.4e   %.4g    %d'%(r['regime'],r['h'],*vals,slope,
                      r['contact_max'],r['prof_cond'],r['steps']))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        rows=[]
        for r in pool.imap(case,[(name,j) for name in ['fixed','scaled'] for j in range(7)]):
            print(r['regime'],r['h'],r['pilot_error'],r['corrected_error'],r['pairs'],flush=True)
            rows.append(r)
    result=report(rows)
    Path('correction.txt').write_text(result)
    with open('correction.csv','w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)
    print(result)

"""Predetermined one-sphere noisy and contact-varying recovery trials.

Run python3 trials.py to regenerate trials.csv and summary.txt.
Only the two disjoint patterns are measured. Full balanced voltage
differences, including the current-carrying pads, are used.
"""
from invert import *
from scipy.optimize import least_squares
from pathlib import Path
import csv, os
from multiprocessing import Pool

NCASES=24
NOISE=(0.,2.e-6,2.e-5,2.e-4)
SEED=902463
EPS=.070
FINE=(12,13,10,32)
MID=(6,9,6,20)
BASE=(0,9,6,20)
COARSE=(4,7,5,16)
solvers=None


def random_problem(case,N):
    rng=np.random.default_rng(SEED+case)
    x,y=rng.uniform(-.185,.185,2)
    d=rng.uniform(.335,.465)
    R=d*rng.uniform(.355,.56)
    R=np.clip(R,.131,.248)
    k=rng.uniform(.24,.62) if case%2==0 else rng.uniform(1.55,3.2)
    b=rng.uniform(.85,1.19)
    # The endpoints are included. The other nuisances are independent.
    z=np.r_[.005,.5,np.exp(rng.uniform(np.log(.005),np.log(.5),N-2))]
    rng.shuffle(z)
    return np.r_[x,y,d,R,k,b,z]


def worker(case):
    global solvers
    sites,D=experiment()
    if solvers is None:
        solvers=[Halfspace(*spec,EPS,sites,azshift=phase) for spec,phase in
                 [(FINE,.55),(MID,.2),(BASE,.2),(COARSE,.2)]]
    fine,mid,base,coarse=solvers
    p=random_problem(case,len(D))
    Ztrue=observed(fine,D,p)
    Z0=observed(fine,D,np.r_[p[:4],1.,p[5:]])
    foreign=disjoint(Ztrue-Z0,D)
    rms=np.sqrt(np.mean(foreign**2))
    result=[]
    for eta in NOISE:
        # Same noise vector at each level to compare degradation for this case.
        noise=np.random.default_rng(SEED*2+case).normal(0.,eta,size=Ztrue.shape)
        noise-=noise.mean(axis=0,keepdims=True)
        Y=Ztrue+noise
        for label,h in [('uniform',base),('cem',coarse)]:
            res,fits=fit(h,D,Y,sign=0,limit=65)
            nfev=sum(x.nfev for x in fits)
            if label=='cem':
                # A short higher-order refit of the selected sign.
                lo=np.r_[-.28,-.28,.303,.125,.11,.60,np.full(len(D),.0003)]
                hi=np.r_[.28,.28,.555,.258,5.0,1.70,np.full(len(D),.89)]
                if res.x[4]>1: lo[4]=1.08
                else: hi[4]=.92
                obj=Residual(mid,D,Y)
                res=least_squares(obj.fun,res.x,jac=obj.jac,bounds=(lo,hi),x_scale='jac',
                                  max_nfev=25,gtol=2.e-9,xtol=1.e-10,ftol=1.e-10)
                nfev+=res.nfev
            q=res.x
            xyz=np.linalg.norm(q[:3]-p[:3])
            ex=xyz/p[3]
            er=abs(q[3]/p[3]-1)
            ek=abs(q[4]/p[4]-1)
            eb=abs(q[5]/p[5]-1)
            ez=max(abs(q[6:]/p[6:]-1))
            sz=int((q[4]-1)*(p[4]-1)>0)
            # Prespecified recovery thresholds, not a clinical criterion.
            passed=int(ex<=.10 and er<=.10 and ek<=.20 and sz)
            row=dict(case=case,sd=eta,method=label,disjoint_rms=rms,center=xyz,
                     center_over_R=ex,rel_R=er,rel_kappa=ek,rel_b=eb,maxrel_z=ez,
                     sign=sz,success=passed,fit_norm=np.linalg.norm(res.fun)/1000,
                     status=res.status,nfev=nfev)
            for i,field in enumerate(['x','y','d','R','kappa','b']+['z%d'%i for i in range(len(D))]):
                row[field]=p[i];row[field+'_fit']=q[i]
            result.append(row)
    return result


def summarize(rows):
    text=['One finite sphere, 20 disks, two disjoint unit l1 drives, 100x contact range.',
          '24 cases per level, same geometries and fresh bounded unknowns by case.',
          'Noise SD is per raw pad voltage before removing each column mean.',
          'Success = center error <=0.1 R, radius error <=10%, contrast ratio error <=20%, correct side of 1.',
          'Medians below. Worst z error taken over all pads first, then median across cases. All errors fractional except sd.',
          'sd        model     center/R  radius    kappa      bulk b    worst z   sign  success  maxit']
    for eta in NOISE:
        for method in ['cem','uniform']:
            sub=[r for r in rows if r['sd']==eta and r['method']==method]
            def get(k):return np.array([r[k] for r in sub])
            stats=[np.median(get(k)) for k in ('center_over_R','rel_R','rel_kappa','rel_b','maxrel_z')]
            text.append('%8.1e  %-8s  '%(eta,method)+' '.join('%9.4g'%x for x in stats)+
                         '  %3d   %2d/%d   %2d'%(sum(get('sign')),sum(get('success')),len(sub),sum(get('status')==0)))
        text.append(' ')
    ref=np.array([r['disjoint_rms'] for r in rows])
    text.append('Undriven-channel RMS inclusion signal min/median/max %.5g %.5g %.5g'%(ref.min(),np.median(ref),ref.max()))
    text.append('Maximum center/R and kappa errors for CEM, including failures')
    for eta in NOISE:
        sub=[r for r in rows if r['sd']==eta and r['method']=='cem']
        text.append('%.1e %.6g %.6g'%(eta,max(x['center_over_R'] for x in sub),max(x['rel_kappa'] for x in sub)))
    return '\n'.join(text)+'\n'


if __name__=='__main__':
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        cases=[]
        for rows in pool.imap(worker,range(NCASES)):
            cases+=rows
            print('Completed case',rows[0]['case'],flush=True)
            with open('trials.csv','w',newline='') as f:
                out=csv.DictWriter(f,fieldnames=list(cases[0]))
                out.writeheader()
                out.writerows(cases)
    msg=summarize(cases)
    Path('summary.txt').write_text(msg)
    print(msg)

"""Fixed rules on 24 new paired cases at three disk radii, with higher-resolution truth."""
from optimized import *
from trials import random_problem
import sys

CASES=24
LEVELS=[0,1,4]
cache={}

def passed(y,p):
    return int(np.linalg.norm(y[:3]-p[:3])<=.1*p[3] and abs(y[3]/p[3]-1)<=.1
           and abs(y[4]/p[4]-1)<=.2 and (p[4]-1)*(y[4]-1)>0)

def trial(item):
    level,no=item
    sites,D=experiment()
    p=random_problem(19000+no,20)
    h=EPS/2**level
    if level not in cache:
        cache.clear()
        cache[level]=(Halfspace(*MID,h,sites,azshift=.2),Halfspace(*FINE,h,sites,azshift=.55))
    mod,truth=cache[level]
    G=basis_kernel(truth,p)
    contacts=.08*np.exp(np.random.default_rng(218100+no).uniform(-1.,1.,(8,20)))
    Z=[exact_flux(truth,G,z,np.eye(20))[1] for z in contacts]
    noise=2.e-6*np.random.default_rng(518100+no).normal(size=(8,20))
    pilot=pilot_fit(mod,np.column_stack([Z[i]@d+noise[i] for i,d in enumerate(D.T)]),D)
    row=dict(case=no,h=h,level=level)
    for name,f in [('truth',p),('pilot',pilot.x)]:
        row.update({name+str(i):x for i,x in enumerate(f[:6])})
    for name,strategy in [('original',design_rows),('optimized',optimized_design)]:
        design,cond=strategy(mod,pilot.x)
        obs=[]
        for i,(d,pair,A) in enumerate(design):
            y=Z[i+2]@d+noise[i+2]
            a,b=pair
            obs.append(np.r_[y[a]-y[b],y[A]-y[b]])
        fit,n,k,pe,ae=solve(mod,pilot.x,design,obs,.08)
        row.update({name+str(i):x for i,x in enumerate(fit[:6])})
        row[name+'_steps']=n
        row[name+'_maxpassive']=pe
        row[name+'_maxactive']=ae
        row[name+'_cond']=k
    return row

def report(rows):
    lines=['24 new one-sphere geometries at each radius on 20 disks. Same 24 cases at each h.',
           'Independent contacts per drive, scale .08. FINE truth, MID correction. Pad noise SD = 2e-6.',
           'h          method       passes   median 6D    RMS 6D      max 6D     steps=12']
    assert len(rows)==CASES*len(LEVELS)
    assert len({(int(r['case']),int(r['level'])) for r in rows})==len(rows)
    for lev in LEVELS:
        subset=[r for r in rows if int(r['level'])==lev]
        def values(name):
            return np.array([[float(r[name+str(j)]) for j in range(6)] for r in subset])
        P=values('truth')
        E={}
        for method in ['pilot','original','optimized']:
            Y=values(method)
            errs=np.linalg.norm(Y-P,axis=1)
            assert np.isfinite(Y).all()
            E[method]=errs
            success=sum(passed(y,p) for y,p in zip(Y,P))
            cap='-' if method=='pilot' else str(sum(int(r[method+'_steps'])==12 for r in subset))
            lines.append('%10.6f %-12s %2d/%d %11.5g %11.5g %11.5g %6s'%(EPS/2**lev,method,success,CASES,np.median(errs),np.sqrt(np.mean(errs**2)),np.max(errs),cap))
        lines.append('Optimized has smaller 6D error than original for %d/%d cases and pilot for %d/%d.'%(
            sum(E['optimized']<E['original']),CASES,sum(E['optimized']<E['pilot']),CASES))
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    if '--audit' not in sys.argv:
        items=[(j,no) for j in LEVELS for no in range(CASES)]
        with Pool(int(os.getenv('JOBS','3'))) as pool,open('holdout.csv','w',newline='') as fh:
            for i,row in enumerate(pool.imap(trial,items)):
                if i==0:
                    w=csv.DictWriter(fh,fieldnames=list(row))
                    w.writeheader()
                w.writerow(row)
                fh.flush()
                if (i+1)%8==0: print('completed',i+1,flush=True)
    with open('holdout.csv') as fh:
        lines=report(list(csv.DictReader(fh)))
    print(lines)
    if '--audit' in sys.argv:
        assert Path('holdout.txt').read_text()==lines
    else:
        Path('holdout.txt').write_text(lines)

"""Two-ball experiment using the same 20 electrodes and two drives as trials.py."""
from two import *
from trials import FINE,MID,COARSE,NOISE,EPS
import csv,os
from multiprocessing import Pool
from pathlib import Path

NCASES=12
SEED=378811
solvers=None


def random_pair(case,M):
    rng=np.random.default_rng(SEED+case)
    a=[]
    for i in [0,1]:
        x=(-1)**(i+1)*rng.uniform(.218,.313)
        y=rng.uniform(-.11,.11)
        d=rng.uniform(.269,.357)
        R=np.clip(d*rng.uniform(.41,.57),.106,.166)
        k=rng.uniform(1.6,3.1) if (case>>i)&1 else rng.uniform(.24,.61)
        a.extend([x,y,d,R,k])
    b=rng.uniform(.85,1.19)
    z=np.r_[.005,.5,np.exp(rng.uniform(np.log(.005),np.log(.5),M-2))]
    rng.shuffle(z)
    return np.r_[a,b,z]


def worker(case):
    global solvers
    sites,D=experiment()
    if solvers is None:
        solvers=[Pair(*spec,EPS,sites,azshift=phase)
                 for spec,phase in [(FINE,.55),(MID,.2),(COARSE,.2)]]
    fine,mid,coarse=solvers
    p=random_pair(case,len(D))
    Y=observed(fine,D,p)
    p0=p.copy();p0[[4,9]]=1.
    sig=disjoint(Y-observed(fine,D,p0),D)
    rms=np.sqrt(np.mean(sig**2))
    rows=[]
    for eta in NOISE:
        noise=np.random.default_rng(SEED*2+case).normal(0.,eta,size=Y.shape)
        V=Y+noise-noise.mean(axis=0,keepdims=True)
        initial,fits=pair_fit(coarse,D,V)
        res,_=pair_fit(mid,D,V,refine=initial.x,limit=25)
        q=res.x
        count=sum(x.nfev for x in fits)+res.nfev
        row=dict(case=case,sd=eta,disjoint_rms=rms,rel_b=abs(q[10]/p[10]-1),
                 maxrel_z=max(abs(q[11:]/p[11:]-1)),fit_norm=np.linalg.norm(res.fun)/1000,
                 status=res.status,nfev=count)
        for i in (0,1):
            u,v=p[i*5:i*5+5],q[i*5:i*5+5]
            er=abs(v[3]/u[3]-1)
            ek=abs(v[4]/u[4]-1)
            ex=np.linalg.norm(u[:3]-v[:3])/u[3]
            sign=int((u[4]-1)*(v[4]-1)>0)
            row['center_over_R%d'%i]=ex
            row['rel_R%d'%i]=er
            row['rel_kappa%d'%i]=ek
            row['sign%d'%i]=sign
            row['success%d'%i]=int(ex<=.10 and er<=.10 and ek<=.20 and sign)
        row['success']=row['success0']*row['success1']
        names=[v+str(j) for j in (0,1) for v in ['x','y','d','R','kappa']]+['b']
        for i,k in enumerate(names+['z%d'%i for i in range(len(D))]):
            row[k]=p[i];row[k+'_fit']=q[i]
        rows.append(row)
    return rows


def summarize(rows):
    lines=['Two simultaneous spheres, constrained to separate preassigned left and right boxes.',
           'Same 20 disks, two disjoint unit l1 drives. All 31 unknowns fitted.',
           'Success for a pair requires BOTH spheres to meet the single-sphere criteria.',
           'The first three statistics are per-sphere fractional medians, over 24 spheres.',
           'The next two are per-case medians. Last columns are counts.',
           'sd         center/R    radius     kappa   bulk b     worst z    sign    balls   pairs  maxit']
    for eta in NOISE:
        group=[r for r in rows if r['sd']==eta]
        def codes(a):return [r[a+str(i)] for i in [0,1] for r in group]
        stats=[np.median(codes(k)) for k in ['center_over_R','rel_R','rel_kappa']]
        stats.extend([np.median([r[k] for r in group]) for k in ['rel_b','maxrel_z']])
        lines.append('%8.1e   '%eta+' '.join('%9.4g'%x for x in stats)+
                     '   %2d/24  %2d/24  %2d/12   %d'%(sum(codes('sign')),sum(codes('success')),
                        sum(r['success'] for r in group),sum(r['status']==0 for r in group)))
    vals=[r['disjoint_rms'] for r in rows]
    lines.append('RMS signal min/median/max %.5g %.5g %.5g'%(min(vals),np.median(vals),max(vals)))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        cases=[]
        for rows in pool.imap(worker,range(NCASES)):
            cases+=rows
            print('Completed case',rows[0]['case'],flush=True)
            with open('pair_trials.csv','w',newline='') as f:
                out=csv.DictWriter(f,fieldnames=list(cases[0]))
                out.writeheader()
                out.writerows(cases)
    msg=summarize(cases)
    Path('pair_summary.txt').write_text(msg)
    print(msg)

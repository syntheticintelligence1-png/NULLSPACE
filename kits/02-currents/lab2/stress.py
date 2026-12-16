"""Assumption violations on a common 20-disk geometry, one sphere.

Simulate the two readings at shifted centers, different contacts, or
both. Fit with nominal centers and a single static contact per pad.
No correction, prior adjustment or extra readout is applied.
"""
from trials import *
import os, csv
from pathlib import Path
from multiprocessing import Pool

NTEST=8
scenarios=[('nominal',0.),('drift',1.e-4),('drift',1.e-3),('drift',1.e-2),
           ('drift',1.e-1),('geometry',1.e-5),('geometry',1.e-4),('geometry',1.e-3)]
local=None


def designs():
    sites,D=experiment()
    dense=np.random.default_rng(34230).normal(size=D.shape)
    dense-=dense.mean(axis=0)
    dense/=abs(dense).sum(axis=0)
    return sites,{'disjoint':D,'dense':dense}


def worker(i):
    global local
    sites,drives=designs()
    if local is None:
        local=[Halfspace(*spec,EPS,sites,azshift=phase) for spec,phase in
               [(FINE,.55),(MID,.2),(COARSE,.2)]]
    fine,mid,coarse=local
    p=random_problem(i,len(sites))
    gen=np.random.default_rng(741100+i)
    drift=gen.choice([-1.,1.],size=len(sites))
    phi=gen.uniform(0.,2*np.pi,size=len(sites))
    displacement=np.stack([np.cos(phi),np.sin(phi)],axis=1)
    data=[]
    nominal=fine.W@fine.forward(p)@fine.W.T
    for case,amount in scenarios:
        if case=='nominal': T1=T2=nominal
        elif case=='drift':
            q=p.copy()
            q[6:]=p[6:]*(1+amount*drift)
            T1=nominal
            T2=fine.W@fine.forward(q)@fine.W.T
        else:
            shifted=Halfspace(*FINE,EPS,sites+amount*displacement,azshift=.55)
            T1=T2=shifted.W@shifted.forward(p)@shifted.W.T
        for label,D in drives.items():
            Y=np.column_stack([T1@D[:,0],T2@D[:,1]])
            delta=Y-nominal@D
            fit1,_=fit(coarse,D,Y,limit=65)
            lo=np.r_[-.28,-.28,.303,.125,.11,.60,np.full(len(D),.0003)]
            hi=np.r_[.28,.28,.555,.258,5.,1.70,np.full(len(D),.89)]
            if fit1.x[4]>1:lo[4]=1.08
            else:hi[4]=.92
            obj=Residual(mid,D,Y)
            fit2=least_squares(obj.fun,fit1.x,jac=obj.jac,bounds=(lo,hi),x_scale='jac',
                               max_nfev=25,gtol=2.e-9,xtol=1.e-10,ftol=1.e-10)
            est=fit2.x
            xe=np.linalg.norm(est[:3]-p[:3])/p[3]
            re=abs(est[3]/p[3]-1); ke=abs(est[4]/p[4]-1)
            side=int((est[4]-1)*(p[4]-1)>0)
            ok=int(side and xe<=.1 and re<=.1 and ke<=.2)
            row=dict(case=i,method=label,perturbation=case,amount=amount,center_over_R=xe,
                     rel_R=re,rel_kappa=ke,sign=side,success=ok,
                     max_voltage_perturbation=abs(delta).max(),residual_norm=np.linalg.norm(fit2.fun)/1000,
                     status=fit2.status)
            for j,name in enumerate(['x','y','d','R','kappa','b']):
                row[name]=p[j];row[name+'_fit']=est[j]
            data.append(row)
    return data


def report(data):
    txt=['Assumption stress tests. Same 20 nominal disks, first 8 single-sphere cases, no added voltage noise.',
         'Drift = absolute fractional contact change between currents, random sign per pad.',
         'Geometry = actual position error per center, common to both drives, unit vector direction sampled per disk.',
         'Medians of fractional errors. Last three columns include all 8 cases.',
         'perturbation amount   drive      center/R   radius    kappa     side  success  maxit']
    for case,amount in scenarios:
        for label in ['disjoint','dense']:
            subset=[r for r in data if r['method']==label and r['perturbation']==case and r['amount']==amount]
            def a(k):return np.array([r[k] for r in subset])
            stats=[np.median(a(k)) for k in ['center_over_R','rel_R','rel_kappa']]
            txt.append('%-11s  %7.1e  %-8s  '%(case,amount,label)+' '.join('%9.4g'%x for x in stats)+
                       '   %d/8    %d/8     %d'%(sum(a('sign')),sum(a('success')),sum(a('status')==0)))
    return '\n'.join(txt)+'\n'


if __name__=='__main__':
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        data=[]
        for rows in pool.imap(worker,range(NTEST)):
            data+=rows
            print('Completed case',rows[0]['case'],flush=True)
            with open('stress.csv','w',newline='') as f:
                out=csv.DictWriter(f,fieldnames=list(data[0]))
                out.writeheader()
                out.writerows(data)
    result=report(data)
    Path('stress.txt').write_text(result)
    print(result)

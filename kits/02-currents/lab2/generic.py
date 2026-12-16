"""Two full-support random balanced patterns on a 25-disk array."""
from two import *
from trials import FINE, MID, COARSE, EPS, NOISE
from pair_trials import random_pair, NCASES, SEED, summarize
from pathlib import Path
import csv,os
from multiprocessing import Pool

solvers=None


def layout():
    coordinates=np.array([(i,j) for i in range(5) for j in range(5)])
    sites=.285*(coordinates-2)+np.random.default_rng(2385).uniform(-.016,.016,(25,2))
    D=np.random.default_rng(34230).normal(size=(25,2))
    D-=D.mean(axis=0)
    D/=abs(D).sum(axis=0)
    assert np.min(abs(D))>0
    return sites,D


def diagonal_projector(D):
    n=len(D)
    P=np.eye(n)-1/n
    B=(P[:,:,None]*D[None,:,:]).transpose(0,2,1).reshape(D.size,-1)
    Q,R=np.linalg.qr(B)
    assert np.linalg.svd(R,compute_uv=False)[-1]>1.e-8
    return np.eye(D.size)-Q@Q.T


def worker(case):
    global solvers
    sites,D=layout()
    if solvers is None:
        solvers=[Pair(*spec,EPS,sites,azshift=phase)
                 for spec,phase in [(FINE,.55),(MID,.2),(COARSE,.2)]]
    fine,mid,coarse=solvers
    p=random_pair(case,len(D))
    Y=observed(fine,D,p)
    p0=p.copy();p0[[4,9]]=1.
    sig=diagonal_projector(D)@(Y-observed(fine,D,p0)).ravel()
    rms=np.sqrt(np.mean(sig**2))
    rows=[]
    for eta in NOISE:
        noise=np.random.default_rng(SEED*2+case).normal(0.,eta,size=Y.shape)
        V=Y+noise-noise.mean(axis=0,keepdims=True)
        initial,fits=pair_fit(coarse,D,V)
        res,_=pair_fit(mid,D,V,refine=initial.x,limit=25)
        q=res.x
        count=sum(x.nfev for x in fits)+res.nfev
        row=dict(case=case,sd=eta,nuisance_projected_rms=rms,rel_b=abs(q[10]/p[10]-1),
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


def generic_summary(cases):
    msg=summarize([dict(r,disjoint_rms=r['nuisance_projected_rms']) for r in cases])
    return msg.replace('Same 20 disks, two disjoint unit l1 drives. All 31 unknowns fitted.',
                       '25 disks, two full-support random balanced unit l1 drives. All 36 unknowns fitted.').replace('RMS signal min','RMS projected signal min')


if __name__=='__main__':
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        cases=[]
        for rows in pool.imap(worker,range(NCASES)):
            cases+=rows
            print('Completed case',rows[0]['case'],flush=True)
            with open('generic.csv','w',newline='') as f:
                out=csv.DictWriter(f,fieldnames=list(cases[0]))
                out.writeheader()
                out.writerows(cases)
    msg=generic_summary(cases)
    Path('generic_summary.txt').write_text(msg)
    print(msg)

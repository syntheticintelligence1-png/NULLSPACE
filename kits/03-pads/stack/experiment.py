"""Check decisions on fresh fine circuits. Exactly equal noise budgets per draw."""
import csv
import time
import json
import platform
import numpy as np
import scipy
from decide import HERE, Cuts, FULL, PPB

def challenge(C,mode,clean,k,rng):
    (a,b),(c,d)=C.limits(mode,0)
    idx=np.flatnonzero((C.h==k)|(C.j==k))
    own=C.h[idx]==k
    lo=np.where(own,c[idx],a[idx])
    hi=np.where(own,d[idx],b[idx])
    V=C.W[idx]@(clean*PPB)
    gap=lo-V
    other=V-hi
    norm=(C.l2 if mode=='rms' else C.l1)[idx]
    best=np.argmin(np.maximum(gap,other)/norm)
    w=C.W[idx[best]].astype(float)
    s=1 if gap[best]>other[best] else -1
    if mode=='rms':
        return s*w/np.linalg.norm(w)
    return s*np.where(w!=0,np.sign(w),rng.choice([-1.,1.],len(w)))

def run():
    atlas=dict(np.load(HERE/'atlas.npz'))
    raw=dict(np.load(HERE/'measurements.npz'))
    assert np.array_equal(atlas['channel'],raw['channel'])
    assert raw['checks'].max()<1e-9
    directions=np.load(HERE/'directions.npz')
    summary=dict(python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,
                 machine=platform.machine(),n_clean=len(raw['truth']),curves=[])
    with (HERE/'trials.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow(['mode','noise','db','case','index','label','verdict','survivors','ns'])
        for mode in ('rms','peak'):
            C=Cuts(atlas,directions[mode])
            rng=np.random.default_rng(704544)
            probes=[]
            for j,(truth,meta) in enumerate(zip(raw['truth'],raw['meta'])):
                k=int(meta[1])
                clean=truth.real
                if mode=='rms':
                    r=rng.normal(size=336)
                    r/=np.linalg.norm(r)
                else: r=rng.choice([-1.,1.],336)
                t=challenge(C,mode,clean,k,rng)
                probes.append((j,k,clean,r,t))
            for db in (60,55,50,48,45,42,40):
                rule=C.rule(mode,db)
                for profile in ('isotropic' if mode=='rms' else 'random_sign','toward_rival'):
                    exact=correct=bad=lost=0
                    times=[]
                    for j,k,clean,r,t in probes:
                        direction=t if profile=='toward_rival' else r
                        scale=np.linalg.norm(clean) if mode=='rms' else FULL/PPB
                        y=np.rint((clean+direction*(10**(-db/20))*scale)*PPB).astype(np.int64)
                        start=time.perf_counter_ns()
                        keep=rule(y,contract=True)
                        label,sites=C.verdict(keep)
                        ns=time.perf_counter_ns()-start
                        times.append(ns)
                        exact+=int(keep==(k,))
                        correct+=int(label==C.labels[k])
                        bad+=int(label!='INDETERMINATE' and label!=C.labels[k])
                        lost+=int(k not in keep)
                        wr.writerow([mode,profile,db,j,k,C.labels[k],label,'|'.join(map(str,keep)),ns])
                    n=len(probes)
                    assert lost==bad==0
                    if db>=(50 if mode=='rms' else 60): assert exact==n
                    summary['curves'].append(dict(mode=mode,profile=profile,db=db,n=n,unique=exact,
                        class_only=correct-exact,abstain=n-correct-bad,wrong=bad,truth_lost=lost,
                        median_ms=np.median(times)/1e6,p95_ms=np.percentile(times,95)/1e6,
                        max_ms=max(times)/1e6))
    print(json.dumps(summary,indent=2))

if __name__=='__main__': run()

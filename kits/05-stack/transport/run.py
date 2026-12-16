"""Independent finite-volume data generation and refinement checks."""
from acoustic import scatter,problem,observe
from cases import specimen,profile,occlusion
from pathlib import Path
import numpy as np
import csv,json,time
BASE=Path(__file__).resolve().parent

def evaluate(n,h,hz,scenario,mask,variant,leaves=4):
    stack,split=specimen(mask,variant,scenario,leaves)
    P=problem(stack,n,h,hz,interface=split)
    release=occlusion(n) if split is not None else None
    row=dict(n=n,refine=h,scenario=scenario,mask=mask,variant=variant,hz=hz,cells=P[2])
    zero=np.zeros((n,n))
    errs=[];iters=[];rms=[];power=[]
    for i,direction in enumerate(['left','right']):
        tx,rx=(profile(n,i,r,variant,scenario) for r in [0,1])
        first,last=(zero,tx) if i else (tx,zero)
        left,right,info=scatter(P,first,last,release)
        returnfield=right if i else left
        a=observe(returnfield,rx)
        row[direction+'_re']=a.real;row[direction+'_im']=a.imag
        rms.extend([np.sqrt(np.mean(abs(tx-1)**2)),np.sqrt(np.mean(abs(rx-1)**2))])
        errs.append(info['error']);iters.append(info['iterations']);power.append(info['power'])
    row.update(error=max(errs),gmres=max(iters),power=max(power),rms=max(rms))
    return row

def summarize(rows):
    groups={}
    for r in rows:
        sc=r['scenario']
        n=r['n']
        key=sc,r['mask'],r['variant'],r['hz']
        v=np.array([complex(r[d+'_re'],r[d+'_im']) for d in ['left','right']])
        groups.setdefault(key,{})[n]=v
    changes={}
    for key,g in groups.items():
        grids=sorted(g)
        for p,q in zip(grids,grids[1:]):
            tag=key[0]+' '+str(p)+' to '+str(q)
            d=np.max(abs(g[q]-g[p]))
            changes.setdefault(tag,[]).append(float(d))
    return dict(rows=len(rows),settings=len(groups),max_error=max(r['error'] for r in rows),
                max_gmres=max(r['gmres'] for r in rows),
                max_power_ratio=max(r['power'] for r in rows),
                max_qualified_rms=max(r['rms'] for r in rows if r['scenario']!='aperture'),
                max_cells=max(r['cells'] for r in rows),
                changes={k:dict(paired=len(x),max=max(x),median=float(np.median(x)))
                         for k,x in changes.items()})

def run(hz=350000):
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    t=time.perf_counter()
    rows=[]
    with (BASE/f'profiles_{hz}.csv').open('w',newline='') as fh:
        def save(n,h,scenario,mask,variant):
            row=evaluate(n,h,hz,scenario,mask,variant)
            if not rows:csv.DictWriter(fh,fieldnames=row).writeheader()
            csv.DictWriter(fh,fieldnames=row).writerow(row)
            rows.append(row)
            fh.flush()
        for n,h,variants in [(64,1,16),(128,2,16),(256,4,3)]:
            for variant in range(variants):
                for mask in range(16):save(n,h,'facial',mask,variant)
            for mask in [0,1,2,4,8,5,15]:save(n,h,'aperture',mask,0)
            print(n,len(rows),time.perf_counter()-t,flush=True)
        for n,h in [(40,1),(80,2),(160,4)]:
            for mask in [1,2,4,8]:save(n,h,'twin',mask,0)
            print(n,len(rows),time.perf_counter()-t,flush=True)
    report=summarize(rows)
    print(json.dumps(report,indent=2))
    (BASE/f'summary_{hz}.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':run()


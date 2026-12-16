"""12 kHz supplementary acoustic test. Both external ports use air loading.
The new observable is the ratio of mean normal *velocity*, not pressure reflection.
"""
import acoustic as ac
from cases import specimen,profile,factors
from dataclasses import replace
from pathlib import Path
import numpy as np
import csv,json
BASE=Path(__file__).resolve().parent
Zair=410. # Pa s / m = Rayl
def setup(mask,variant):
    stack,_=specimen(mask,variant)
    draw=factors(variant)
    air_at=iter([j for j in range(4) if mask&(1<<j)])
    return [replace(m,loss=.025+.015*draw[next(air_at),4,3]) if m.name=='air' else m for m in stack]

def evaluate(n,h,hz,mask,variant,P,kind='profile'):
    # Both velocities have the same sign convention, increasing z.
    # For Tx=L, Z0*vL=incidentL-outgoingL, Z0*vR=outgoingR.
    # For Tx=R, Z0*vL=-outgoingL, Z0*vR=outgoingR-incidentR.
    outputs=[]
    for side in ('L','R'):
        illum=profile(n,int(side=='R'),0,variant) if kind=='profile' else np.ones((n,n))
        zero=np.zeros_like(illum)
        iL,iR=(illum,zero) if side=='L' else (zero,illum)
        oL,oR,info=ac.scatter(P,iL,iR)
        PL,PR=iL+oL,iR+oR
        VL,VR=iL-oL,oR-iR
        incident=VL if side=='L' else -VR
        transmitted=VR if side=='L' else -VL
        alpha=incident.mean()/transmitted.mean()
        rec=dict(n=n,refine=h,mask=mask,variant=variant,hz=hz,tx=side,illumination=kind,
                 ref_Rayl=ac.Z0,**info)
        for name,x in [('pL',PL.mean()),('pR',PR.mean()),('zvL',VL.mean()),('zvR',VR.mean()),('ratio',alpha)]:
            rec[name+'_re']=x.real;rec[name+'_im']=x.imag
        rec['tx_rms']=np.sqrt(np.mean(abs(illum-1)**2))
        rec['vL_fluct']=np.sqrt(np.mean(abs(VL-VL.mean())**2))
        rec['vR_fluct']=np.sqrt(np.mean(abs(VR-VR.mean())**2))
        outputs.append(rec)
    return outputs

def run(hz=12000):
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    base=ac.Z0
    ac.Z0=Zair
    try:
        rows=[]
        with (BASE/f'air_{hz}.csv').open('w',newline='') as fh:
            for n,h in [(32,1),(64,2),(128,4)]:
                for variant in range(16):
                    for mask in (11,13):
                        P=ac.problem(setup(mask,variant),n,h,hz)
                        for kind in ['flat','profile']:
                            r=evaluate(n,h,hz,mask,variant,P,kind)
                            if not rows:
                                writer=csv.DictWriter(fh,fieldnames=r[0]);writer.writeheader()
                            writer.writerows(r);fh.flush();rows.extend(r)
            print(len(rows),'air observations')
        summary(rows,hz)
    finally:ac.Z0=base

def summary(rows,hz):
    data={}
    for r in rows:
        data[r['n'],r['mask'],r['variant'],r['tx'],r['illumination']]=complex(r['ratio_re'],r['ratio_im'])
    doubles={};limits={};profile_error=0
    for (n,mask,v,side,kind),q in data.items():
        k=f'{mask} tx={side}'
        limits.setdefault(k,[]).append(q)
        profile_error=max(profile_error,abs(q-data[n,mask,v,side,'flat']))
        if n>32:
            key=f'{n//2} to {n}'
            doubles.setdefault(key,[]).append(abs(q-data[n//2,mask,v,side,kind]))
    report=dict(rows=len(rows),max_cells=max(r['cells'] for r in rows),
                max_error=max(r['error'] for r in rows),
                max_power=max(r['power'] for r in rows),
                max_profile_to_flat_difference=profile_error,
                max_abs_ratio_change={k:max(v) for k,v in doubles.items()},
                limits={k:[min(z.real for z in x),max(z.real for z in x),
                           min(z.imag for z in x),max(z.imag for z in x)] for k,x in limits.items()})
    print(json.dumps(report,indent=2))
    (BASE/f'air_{hz}.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':run()


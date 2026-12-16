"""Full-face, unit flat pressure inputs, cosine aperture observations."""
from acoustic import problem,scatter,cos
from cases import specimen,occlusion
from pathlib import Path
import numpy as np
import csv,json
BASE=Path(__file__).resolve().parent
MODES=((0,0),(1,1),(2,0),(0,2),(2,2))
def evaluate(n,h,hz,mask,variant):
    stack,split=specimen(mask,variant,'twin' if mask else 'facial')
    P=problem(stack,n,h,hz,interface=split)
    release=occlusion(n) if mask else None
    zero=np.zeros((n,n)); unit=np.ones_like(zero)
    rows=[]
    for side in ('L','R'):
        u,v=(unit,zero) if side=='L' else (zero,unit)
        left,right,info=scatter(P,u,v,release)
        a,b=cos(left)/n,cos(right)/n
        for i,j in MODES:
            rows.append(dict(n=n,refine=h,mask=mask,variant=variant,hz=hz,tx=side,i=i,j=j,
                    left_re=a[i,j].real,left_im=a[i,j].imag,right_re=b[i,j].real,right_im=b[i,j].imag,
                    **info))
    assert abs(complex(rows[0]['right_re'],rows[0]['right_im'])-
               complex(rows[5]['left_re'],rows[5]['left_im']))<1e-8
    return rows

def run(hz=350000):
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    results=[]
    with (BASE/f'modes_{hz}.csv').open('w',newline='') as fh:
        for n,h,count in [(40,1,10),(80,2,10),(160,4,3),(320,8,1)]:
            for variant in range(count):
                for mask in [0,1,2,4,8]:
                    rows=evaluate(n,h,hz,mask,variant)
                    if not results:
                        writer=csv.DictWriter(fh,fieldnames=rows[0]);writer.writeheader()
                    writer.writerows(rows);fh.flush();results.extend(rows)
            print(n,len(results),flush=True)
    data={}
    for x in results:
        key=x['mask'],x['variant'],x['tx'],x['i'],x['j']
        z=np.array([complex(x[t+'_re'],x[t+'_im']) for t in ('left','right')])
        data.setdefault(key,{})[x['n']]=z
    changes={}
    for p,q in [(40,80),(80,160),(160,320)]:
        changes[f'{p} to {q}']=max(abs(r[p]-r[q]).max() for r in data.values() if q in r)
    rep=dict(rows=len(results),cells=max(x['cells'] for x in results),
             max_error=max(x['error'] for x in results),max_gmres=max(x['iterations'] for x in results),
             changes=changes)
    print(json.dumps(rep,indent=2))
    (BASE/f'modes_{hz}.json').write_text(json.dumps(rep,indent=2)+'\n')
if __name__=='__main__':run()


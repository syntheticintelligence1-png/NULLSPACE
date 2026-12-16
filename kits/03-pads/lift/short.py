"""Test sparse certificates against both full-face and moved-pad volume FEM."""
import sys, json, csv, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sparse'))
from verify import Protocol, certify_minimum, STACK, PPB
import numpy as np

def bench():
    assert __debug__
    A=dict(np.load(STACK/'atlas.npz'))
    print(certify_minimum(A))
    full=np.load(ROOT.parent/'solid/solid.npz')
    moved=np.load(ROOT/'offsets.npz')
    assert np.array_equal(A['channel'],full['channel'])
    assert np.array_equal(full['meta'][:,0],moved['ID'])
    assert len(moved['ID'])==291
    rng=np.random.default_rng(3832)
    rows=[]
    with open(ROOT/'short.csv','w') as fp:
        w=csv.writer(fp);w.writerow(['drives','face','db','trial','truth','noise','unique_id','elapsed_ns'])
        for n in (3,4):
            P=Protocol(A,n)
            assert P.C.threshold('rms')==[2893940,3555472][n-3]
            rule=P.rule(P.db)
            for name,db in [('full',full),('offset',moved)]:
                times=[]
                for j,(v,k) in enumerate(zip(db['features'],moved['ID'])):
                    x=v.real[P.I]
                    # Isotropic and direction of the nearest nominal rival corner
                    other=A['Y'][np.arange(97)!=k][:,:,P.I].reshape(-1,len(x))/PPB-x
                    r=other[np.argmin(np.linalg.norm(other,axis=1))]
                    for label,u in [('isotropic',rng.normal(size=x.size)),('rival',r)]:
                        y=np.rint(PPB*(x+u*10**(-P.db/20)*np.linalg.norm(x)/np.linalg.norm(u))).astype(np.int64)
                        t=time.perf_counter_ns()
                        ids=rule(y,contract=True)
                        verdict=P.C.verdict(ids)
                        elapsed=time.perf_counter_ns()-t
                        assert ids==(k,) and verdict[0]==A['label'][k]
                        times.append(elapsed)
                        w.writerow([n,name,P.db,j,k,label,ids[0],elapsed])
                rows.append(dict(n=n,face=name,db=P.db,passes=len(times),median_ms=np.median(times)/1e6,p95_ms=np.percentile(times,95)/1e6,max_ms=max(times)/1e6))
    (ROOT/'short.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(rows)
if __name__=='__main__':bench()

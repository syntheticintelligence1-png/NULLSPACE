"""Independently re-evaluate the saved witnesses. No optimizer is imported."""
import argparse
import json
import math
import numpy as np
from decide import HERE, Cuts, db_upper, PPB, FULL

def check(rebuild=True):
    if not __debug__: raise RuntimeError("Checks require normal Python")
    atlas=dict(np.load(HERE/'atlas.npz'))
    if rebuild:
        from envelope import build,FS,TICK
        assert FS==FULL and TICK==PPB
        rebuilt=build()
        assert all(np.array_equal(v,atlas[k]) for k,v in rebuilt.items())
    directions=np.load(HERE/'directions.npz')
    result={}
    for mode in ('rms','peak'):
        C=Cuts(atlas,directions[mode])
        limit=C.threshold(mode)
        assert limit>=db_upper(50 if mode=='rms' else 60)
        assert C.gap(mode,limit).min()>0 and C.gap(mode,limit+1).min()<=0
        k=C.gap(mode,limit+1).argmin()
        tests=[]
        for db in (60,55,50,48,46,44,42,40):
            unresolved=C.gap(mode,db_upper(db))<=0
            excluded=np.unique(np.r_[C.h[unresolved],C.j[unresolved]])
            cross=unresolved & (C.labels[C.h]!=C.labels[C.j])
            bad_class=np.unique(np.r_[C.h[cross],C.j[cross]])
            tests.append(dict(db=db,unseparated_pairs=int(unresolved.sum()),
                 sites_guaranteed=97-len(excluded),classes_guaranteed=97-len(bad_class)))
        rule=C.rule(mode,60)
        for j in range(97):
            for corner in (0,1,2,3):
                assert rule(atlas['Y'][j,corner],contract=True)==(j,)
        for bad in (np.zeros(336),np.full(336,-(2**63)),np.zeros(335,dtype=np.int64),
                    np.full(336,99_000_000,dtype=np.int64)):
            assert rule(bad,contract=True)==()
        assert rule(atlas['Y'][0,0])==()
        result[mode]=dict(verified_pairs=len(C.h),ppb=limit,db=-20*math.log10(limit/PPB),
            limiting_example=[int(C.h[k]),int(C.j[k])],
            max_support=int(np.count_nonzero(C.W,axis=1).max()),guarantees=tests)
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--saved-atlas',action='store_true',help='skip rebuilding the rational atlas')
    args=parser.parse_args()
    print(json.dumps(check(not args.saved_atlas),indent=2))

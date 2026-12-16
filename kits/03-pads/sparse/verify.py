"""Replay exact sparse-design existence and minimality. No optimizer needed."""
import itertools,json,math,sys,time
import numpy as np
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
STACK=ROOT.parent/'stack'
sys.path.insert(0,str(STACK))
from decide import Cuts,root_rows,PPB,db_upper

def columns(drives):
    return np.array([14*d+j for d in drives for j in range(14)])

def certify_minimum(A):
    # Check an overlap for each nonempty subset of up to three distinct drives.
    choices=json.loads((ROOT/'overlap.json').read_text())
    targets={1:1000000,2:1000000,3:3162277}
    assert targets[3]**2*100000<=PPB**2
    seen=set()
    worst={n:0 for n in targets}
    for drives,h,j,z in choices:
        k=tuple(drives)
        assert 1<=len(k)<=3 and k==tuple(sorted(set(k))) and k not in seen
        assert all(type(d)==int and 0<=d<24 for d in k)
        seen.add(k)
        assert type(h)==type(j)==int and 0<=h<j<97
        assert len(z)==8 and all(type(n)==int and n>=0 for n in z)
        assert sum(z[:4])==sum(z[4:])>0
        I=columns(k)
        Y=A['Y'][[h,j]][:,:,I].reshape(8,-1)
        E=A['E'][[h,j]][:,:,I].reshape(8,-1)
        S=root_rows(Y)+root_rows(E)
        w=np.array(z,dtype=object)
        center=w[:4]@Y[:4]-w[4:]@Y[4:]
        radius=w@(E+1)
        distance=np.maximum(abs(center)-radius,0)
        scale=int(w@S)
        # Exact squared test for intersection of weighted corner boxes
        # plus Euclidean balls, with outward signal-norm envelopes.
        top=int(distance@distance)*PPB**2
        den=scale**2
        a=math.isqrt(top//den)
        if a*a*den<top: a+=1
        assert a<=targets[len(k)],(k,h,j,a)
        worst[len(k)]=max(worst[len(k)],a)
    assert seen=={k for n in (1,2,3) for k in itertools.combinations(range(24),n)}
    return dict(checked=len(seen),largest_overlap_radius_ppb=worst)

class Protocol:
    def __init__(self,A,n):
        saved=np.load(ROOT/f'w{n}.npz')
        d=tuple(map(int,saved['drives']))
        assert n in [3,4] and len(d)==n and d==tuple(sorted(set(d))) and 0<=min(d)<=max(d)<24
        self.drives=d
        self.I=I=columns(d)
        self.W=W=saved['W']
        assert W.dtype==np.int64 and W.shape==(4656,14*n)
        # Zero embedding reuses every stack safety and overflow check.
        # It also recomputes the signal norm using only the retained outputs.
        B=dict(A)
        for key in ['Y','E']:
            B[key]=np.zeros_like(A[key])
            B[key][:,:,I]=A[key][:,:,I]
        W0=np.zeros((4656,336),dtype=np.int64)
        W0[:,I]=W
        self.C=Cuts(B,W0)
        assert np.array_equal(self.C.signal,root_rows(A['Y'][:,:,I])+root_rows(A['E'][:,:,I]))
        self.db=60 if n==3 else 50
        self.endpoints=A['channel'][::14,:2][list(d)].tolist()

    def rule(self,db):
        C=self.C
        (a,b),(c,d)=C.limits('rms',db_upper(db))
        def keep(y,*,contract=False):
            if contract is not True: return ()
            if not isinstance(y,np.ndarray) or y.shape!=(self.W.shape[1],) or y.dtype!=np.int64: return ()
            if y.min() < -100_000_000 or y.max()>100_000_000: return ()
            x=self.W@y
            ok=np.ones(97,dtype=bool)
            ok[C.h[(x<a)|(x>b)]]=False
            ok[C.j[(x<c)|(x>d)]]=False
            return tuple(map(int,np.flatnonzero(ok)))
        return keep

def positive(A,raw,n):
    P=Protocol(A,n)
    C=P.C
    ppb=C.threshold('rms')
    assert ppb>=db_upper(P.db)
    assert C.gap('rms',ppb).min()>0 and C.gap('rms',ppb+1).min()<=0
    keep=P.rule(P.db)
    for h in range(97):
        for u in range(4):
            assert keep(A['Y'][h,u,P.I],contract=True)==(h,)
    assert not keep(A['Y'][0,0,P.I])
    rng=np.random.default_rng(554+len(P.drives))
    times=[]
    for v,meta in zip(raw['truth'],raw['meta']):
        x=v.real[P.I]
        error=rng.normal(size=len(x))
        error*=10**(-P.db/20)*np.linalg.norm(x)/np.linalg.norm(error)
        y=np.rint(PPB*(x+error)).astype(np.int64)
        t=time.perf_counter_ns()
        ids=keep(y,contract=True)
        verdict=C.verdict(ids)
        times.append((time.perf_counter_ns()-t)/1e6)
        assert ids==(int(meta[1]),)
    return dict(drives=P.drives,source_sink=P.endpoints,outputs=len(P.I),guaranteed_ppb=ppb,
                db=-20*math.log10(ppb/PPB),all_pairs=len(C.h),test_db=P.db,
                unique=len(times),median_ms=np.median(times),p95_ms=np.percentile(times,95),
                max_ms=max(times))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python with assertions enabled')
    A=dict(np.load(STACK/'atlas.npz'))
    raw=dict(np.load(STACK/'measurements.npz'))
    assert np.array_equal(A['channel'],raw['channel'])
    print(json.dumps(dict(minimality=certify_minimum(A),
                          protocols=[positive(A,raw,k) for k in (3,4)]),indent=2))

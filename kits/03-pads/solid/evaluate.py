"""Evaluate already-saved FE observations against an unchanged integer inverse."""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import sys, csv, json, hashlib, time, platform
from pathlib import Path
import numpy as np
import scipy
ROOT=Path(__file__).resolve().parent
ATLAS=ROOT.parent/'stack'
sys.path.insert(0,str(ATLAS))
from decide import Cuts, PPB

def network_check(de,fe):
    # Diagnostic only. This reference has no role in the FE solver or the classifier.
    rods=de['rods']
    lo=rods//2; hi=lo+rods%2
    idx=np.array([1,4,16])
    B=(np.eye(64)[lo@idx]-np.eye(64)[hi@idx])[:,:-1]
    a,b,p=de['channel'].T
    D=np.eye(63)[a]-np.eye(63)[b]
    Q=np.eye(63)[p]-(np.pad(np.ones((1,16)),((0,0),(0,47)))-np.eye(63)[a]-np.eye(63)[b])/14.
    data=[]
    for sig,x,err in zip(de['sigma'],fe,de['errors']):
        L=B.T@(sig[64:,None]*B)
        GG=np.linalg.solve(L,np.eye(63))
        P=D@GG
        expected=(P*Q).sum(1)
        scale=np.sqrt((P*D).sum(1)*((Q@GG)*Q).sum(1))
        data.append([max(abs(x-expected)),max(abs(x-expected)/scale),
                     max((abs(x-expected)+err[-1])/scale),np.linalg.norm(x-expected)/np.linalg.norm(expected),
                     max(abs(L@GG-np.eye(63)).ravel())])
    return dict(zip(['max_abs_fe_graph','max_energy_relative_fe_graph','max_energy_relative_incl_residual_screen',
                     'max_normalized_l2_fe_graph','max_graph_identity_residual'],np.max(data,axis=0)))

def rival_direction(C,y,k):
    # Deterministic nuisance direction, not an optimizer over the RMS sphere.
    (a,b),(c,d)=C.limits('rms',0)
    idx=np.flatnonzero((C.h==k)|(C.j==k))
    own=C.h[idx]==k
    val=C.W[idx]@(y*PPB)
    right=np.where(own,c[idx],a[idx])-val
    left=val-np.where(own,d[idx],b[idx])
    h=np.argmin(np.maximum(right,left)/C.l2[idx])
    v=C.W[idx[h]].astype(float)
    return (1 if right[h]>=left[h] else -1)*v/np.linalg.norm(v)

def evaluate():
    a=np.load(ATLAS/'atlas.npz')
    C=Cuts(a,np.load(ATLAS/'directions.npz')['rms'])
    details=dict(machine=platform.machine(),numpy=np.__version__,scipy=scipy.__version__,
                 python=platform.python_version(),longdouble_eps=float(np.finfo(np.longdouble).eps))
    details['sha256']={file:hashlib.sha256((ATLAS/file).read_bytes()).hexdigest()
                       for file in ('atlas.npz','directions.npz','decide.py')}
    with (ROOT/'cases.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['n','row','profile','db','index','true_label','verdict','survivors','ns'])
        for filename in ('solid','refined'):
            de=dict(np.load(ROOT/(filename+'.npz')))
            raw=de['features']
            n=int(de['n'])
            assert np.array_equal(de['channel'],a['channel'])
            assert np.all(de['beta'].real>0)
            assert np.all(np.isfinite(raw))
            assert len(raw)==(291 if n==2 else 6)
            assert np.allclose(np.ptp(np.log(abs(de['beta'])),axis=2),np.log(de['meta'][:,4,None]))
            info=dict(cases=len(raw),dofs=int(de['dofs']),cells=208*n**3,max_abs_imaginary=float(np.max(abs(raw.imag))),
                      max_raw_abs=float(np.max(abs(de['raw']))),max_abs_real_passive=float(np.max(abs(raw.real))),
                      max_errors=np.max(de['errors'],axis=0).tolist(),curves=[])
            info.update(network_check(de,raw))
            if n==2:
                base={(int(k),int(c)):t for (k,c,*_),t in zip(de['meta'],raw)}
            else:
                d=np.array([t-base[int(k),int(c)] for (k,c,*_),t in zip(de['meta'],raw)])
                info['max_abs_mesh_shift']=np.max(abs(d))
                info['max_rel_mesh_shift']=np.max(np.linalg.norm(d,axis=1)/np.linalg.norm(raw,axis=1))
            cases=[]
            for j,((k,c,*_),clean) in enumerate(zip(de['meta'],raw.real)):
                k=int(k)
                rng=np.random.default_rng(102129+1000*int(c)+k)
                u=rng.normal(size=336)
                rnd=u/np.linalg.norm(u)
                rival=rival_direction(C,clean,k)
                cases.append((j,k,clean,rnd,rival))
            for db in (60,50,45,40):
                rule=C.rule('rms',db)
                for profile in ('isotropic','toward_rival'):
                    timings=[]
                    unique=label_only=abstain=wrong=miss=0
                    for j,k,clean,rnd,rival in cases:
                        u=rnd if profile=='isotropic' else rival
                        x=clean+(10**(-db/20)*np.linalg.norm(clean))*u
                        y=np.rint(PPB*x).astype(np.int64)
                        start=time.perf_counter_ns()
                        keep=rule(y,contract=True)
                        label,loc=C.verdict(keep)
                        dt=time.perf_counter_ns()-start
                        timings.append(dt)
                        if k not in keep: miss+=1
                        if label=='INDETERMINATE':abstain+=1
                        elif label!=C.labels[k]:wrong+=1
                        elif keep==(k,):unique+=1
                        else:label_only+=1
                        writer.writerow([n,j,profile,db,k,C.labels[k],label,'|'.join(map(str,keep)),dt])
                    info['curves'].append(dict(profile=profile,db=db,unique=unique,label_only=label_only,
                        abstain=abstain,wrong=wrong,true_site_excluded=miss,
                        median_ms=np.median(timings)*1e-6,p95_ms=np.percentile(timings,95)*1e-6,max_ms=max(timings)*1e-6))
                    assert wrong==miss==0
                    if db>=50: assert unique==len(raw)
            details[filename]=info
    (ROOT/'results.json').write_text(json.dumps(details,indent=2)+'\n')
    print(json.dumps(details,indent=2))
if __name__=='__main__': evaluate()

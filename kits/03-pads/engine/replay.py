"""Run the passive atlas on the independently generated head scans.
A label refers to synthetic conductivity, never a patient or treatment.
"""
from atlas import BASE, PASS, D, ROWS, SITES, J, Q
import numpy as np
import time, csv, json, platform
A=np.load(BASE/'atlas.npz')
C=A['centers']; R=A['radii']
assert C.dtype==R.dtype==np.int64 and C.shape==R.shape==(7,680)
assert np.array_equal(A['rows'],ROWS) and (R>0).all() and max(abs(C).max(),R.max())<10**11
NONE=('INDETERMINATE',())
def decode_nv(y,q,*,contract=False):
    """Guarded integer kernel. Caller must establish model inclusion and error bound."""
    if contract is not True or type(q)!=int or not 0<=q<=10**11:return NONE
    if not isinstance(y,np.ndarray) or y.dtype!=np.int64 or y.shape!=(680,):return NONE
    if y.min() < -10**11 or y.max()>10**11:return NONE
    keep=np.flatnonzero(np.all(np.abs(C-y)<=R+q,axis=1)).tolist()
    labels={ROWS[k][0] for k in keep}
    if len(labels)==1 and 'N' not in labels: return ('BOX_'+next(iter(labels)),tuple(keep))
    return ('INDETERMINATE',tuple(keep))

def regions(keep):
    return [tuple((j-r,j+r) for j in SITES.get(site,[0]*3)) for k in keep
                if (site:=ROWS[k][1])!='none' for r in [120 if site=='other' else 2]]

def encode(y):
    if y.shape!=(2,10,17) or not np.isfinite(y).all() or abs(y).max()>99:
        raise ValueError('invalid simulated input')
    return np.rint(1.e9*np.stack([y.real,y.imag],axis=1).ravel()).astype(np.int64)

def export(y,q):
    lines=[str(q),' '.join(map(str,y))]
    for n,(l,s) in enumerate(ROWS):
        region='-' if l=='N' else ' '.join(str(i) for l0,h0 in regions([n])[0] for i in [(l0+h0)//2,(h0-l0)//2])
        lines.append(('O' if l=='N' else l)+' '+region+' '+' '.join(map(str,np.column_stack([C[n],R[n]]).ravel())))
    (BASE/'scan_for_lean.txt').write_text('\n'.join(lines)+'\n')

def passive(U):
    w=np.take_along_axis(U,np.array(PASS)[None],axis=-1)
    return w[...,1:]-w[...,:1]

def norm(x): return np.linalg.norm(x.ravel())
def main():
    assert __debug__
    rng=np.random.default_rng(9371)
    x=dict(np.load(BASE.parent/'truth/scans.npz'))
    assert np.allclose(x['I'],.0005*D)
    assert np.array_equal(x['Y'],np.array([passive(u) for u in x['U']]))
    assert decode_nv(np.zeros(680,dtype=np.int64),0)==NONE
    for y in [np.zeros(679,dtype=np.int64),np.zeros(680),np.full(680,-2**63)]:
        assert decode_nv(y,0,contract=True)==NONE
    # Even perfect measurements admit a common point in every outer box.
    assert len(decode_nv(np.zeros(680,dtype=np.int64),0,contract=True)[1])==7
    summary={'n':len(x['Y']),'python':platform.python_version(),'cpu':platform.machine(),
             'max_center_over_radius':float((abs(C)/R).max()),'curves':[]}
    with open(BASE/'overlap.csv','w') as fp:
        w=csv.writer(fp);w.writerow(['body','spread','location','ml','ratio_raw','ratio_passive','relative_gap_over_raw_healthy','relative_gap_over_passive_healthy'])
        groups=[]
        for j in np.flatnonzero(x['label']=='H'):
            assert x['label'][j+1]=='I' and np.array_equal(x['z'][j],x['z'][j+1])
            def ratios(y):
                a,b=y[j:j+2]
                return norm(a-b)/(norm(a)+norm(b)),norm(a-b)/norm(y[(j//13)*13])
            r,u=ratios(x['U']);s,v=ratios(x['Y'])
            w.writerow([*(x[k][j] for k in ('body','spread','location','volume')),r,s,u,v])
            groups.append([r,s])
    with open(BASE/'trials.csv','w') as fp:
        w=csv.writer(fp);w.writerow(['noise_reference','dB','scan','truth','verdict','survivors','nearest_row_miss_nV','q_nV','time_ns'])
        for source in ['U','Y']:
            samples=x[source]
            z=rng.normal(size=samples.shape)+1j*rng.normal(size=samples.shape)
            for db in [40,45,50,55,60,65,70]:
                eps=10**(-db/20)
                times=[]; states=[]; labels=[]; missed=0; h_to_i=0
                for j,(a,noise) in enumerate(zip(samples,z)):
                    # Noise direction uniform on the sphere; fixed aggregate norm.
                    y=a+(eps*norm(a)/norm(noise))*noise
                    start=time.perf_counter_ns()
                    # From ||e|| <= eps||clean|| infer eps||measurement||/(1-eps).
                    # sqrt(2) bounds one raw difference, in the raw norm convention.
                    factor=np.sqrt(2) if source=='U' else 1.
                    q=int(np.ceil(1e9*factor*eps*norm(y)/(1-eps)))+1
                    b=encode(passive(y) if source=='U' else y)
                    verdict,keep=decode_nv(b,q,contract=True)
                    _=regions(keep)
                    times.append(time.perf_counter_ns()-start)
                    if source=='U' and db==60 and j==20: export(b,q)
                    states.append(len(keep));labels.append(verdict)
                    truth=x['label'][j]
                    if not any(ROWS[k]==(truth,x['location'][j]) for k in keep): missed+=1
                    if truth=='H' and verdict=='BOX_I': h_to_i+=1
                    w.writerow([source,db,j,truth,verdict,'|'.join(map(str,keep)),int(np.max(abs(C-b)-R,axis=1).min()-q),q,times[-1]])
                summary['curves'].append(dict(source=source,db=db,
                    matched_pairs_overlap=int(np.sum(np.array(groups)[:,0 if source=='U' else 1]<=eps)),
                    H_to_I=h_to_i,declared=len(labels)-labels.count('INDETERMINATE'),
                    truth_missed=missed,min_kept=min(states),max_kept=max(states),
                    median_ms=float(np.median(times)/1e6),p95_ms=float(np.percentile(times,95)/1e6),
                    max_ms=float(np.max(times)/1e6)))
    (BASE/'evaluation.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
if __name__=='__main__':main()

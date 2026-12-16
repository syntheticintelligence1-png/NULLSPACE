"""Change the pad support in the independent Q1 assembly. The inverse is frozen."""
import sys,os
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'solid'))
import continuum as fe
from evaluate import Cuts, ATLAS, rival_direction, PPB, network_check
import numpy as np, time, json, csv

def move(a,masks):
    n=a['n']
    b=a.copy()
    T=a['T'].copy()
    areas=[]
    Ps=[]
    c=fe.grid(2,2)
    for e,mask in enumerate(masks):
        M=np.zeros(((n+1)**2,)*2,dtype=np.int64)
        for pos in fe.grid(n,2)[mask]:
            j=(pos+c)@np.array([n+1,1])
            M[np.ix_(j,j)]+=np.prod(1+(c[:,None]==c),axis=2)
        Z=M.astype(fe.LD)/(36*n*n)
        w=Z.sum(0); A=w.sum()
        assert abs(A-mask.mean())<1e-14 and A>=.24999999
        Ps.append((Z-np.outer(w,w)/A)[1:,1:]/fe.SCALE**2)
        T[a['face'][e],e]=w[1:]/(A*fe.SCALE)
        areas.append(A)
    b.update(T=T,P=np.array(Ps))
    return b,np.array(areas,dtype=float)

def main():
    assert __debug__
    a=fe.assembly(2); rng=np.random.default_rng(49955)
    C=Cuts(np.load(ATLAS/'atlas.npz'),np.load(ATLAS/'directions.npz')['rms'])
    assert np.array_equal(fe.CHANNEL,np.load(ATLAS/'atlas.npz')['channel'])
    data=[]; errors=[]; sig=[]; footprint=[]; truth=[]
    for sample in range(291):
        corner,k=divmod(sample,97)
        # All quarter pads, then L shapes, then mixed.
        size=([1]*16 if corner==0 else [3]*16 if corner==1 else rng.choice([1,3,4],16))
        mask=np.array([rng.permutation(4)<r for r in size])
        b,area=move(a,mask)
        s,beta,meta=fe.parameters(b['rods'],k,corner)
        raw,y,err=fe.solve_fe(b,s,beta)
        # solve_fe reports mean potential + I/beta. I=0 on every feature
        # used here. For this diagnostic adjust active pads to actual area.
        raw+=(fe.I/beta*(1/area[:,None]-1)).T
        q=np.array([raw[d,p]-raw[d,p].mean() for d,p in enumerate(fe.SENSE)])
        assert np.max(abs(q.ravel()-y))<1e-12
        data.append(y); errors.append(err); sig.append(s); footprint.append(mask); truth.append(k)
    data=np.array(data)
    checks=network_check(dict(rods=a['rods'],channel=fe.CHANNEL,sigma=sig,errors=errors),data)
    checks.pop('max_energy_relative_incl_residual_screen')
    np.savez_compressed(ROOT/'offsets.npz',features=data,masks=footprint,ID=truth)
    checks['tests']=[]
    profiles=[]
    for k,x in zip(truth,data.real):
        u=rng.normal(size=336); u/=np.linalg.norm(u)
        profiles.append([u,rival_direction(C,x,k)])
    with open(ROOT/'offsets.csv','w') as f:
        w=csv.writer(f);w.writerow(['db','profile','row','truth','retained','ns'])
        for db in (60,50,45,40):
            rule=C.rule('rms',db)
            for a,name in enumerate(('isotropic','toward_rival')):
                times=[]; tallies=np.zeros(3,int)
                for j,(k,x) in enumerate(zip(truth,data.real)):
                    y=np.rint((x+10**(-db/20)*np.linalg.norm(x)*profiles[j][a])*PPB).astype(np.int64)
                    t=time.perf_counter_ns()
                    keep=rule(y,contract=True)
                    verdict=C.verdict(keep)
                    times.append(time.perf_counter_ns()-t)
                    assert k in keep and (db<50 or keep==(k,))
                    tallies[0 if len(keep)==1 else 2 if verdict[0]=='INDETERMINATE' else 1]+=1
                    w.writerow([db,name,j,k,str(keep),times[-1]])
                checks['tests'].append(dict(db=db,profile=name,unique_classOnly_abstain=tallies.tolist(),
                    median_ms=np.median(times)*1.e-6,max_ms=max(times)*1.e-6))
    (ROOT/'offsets.json').write_text(json.dumps(checks,indent=2)+'\n')
    print(checks)
if __name__=='__main__': main()

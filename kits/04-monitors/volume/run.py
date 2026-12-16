"""Reproduce the 3D numerical evidence. Run from this folder, assertions on."""
from fv import *
import json,time

KS=(1.,3.,8.,8.7,28.)
RIN=1e5
def params(variant):
    rng=np.random.default_rng(14875+variant)
    factors=rng.uniform(.95,1.05,7)
    if variant==0: factors[:]=1
    if variant in (1,3,5,7): factors[:]=.95
    if variant in (2,4,6,8): factors[:]=1.05
    if variant in (9,10): factors=np.array([.95,1.05,.95,1.05,.95,1.05,.95])[::1] if variant==9 else np.array([1.05,.95,1.05,.95,1.05,.95,1.05])
    mask=rng.integers(12,size=4)
    if variant in (0,1,2): mask[:]=0
    if variant in (3,4): mask=[4,2,3,1]
    if variant in (5,6): mask=[5,6,6,5]
    if variant in (7,8): mask=[7,7,7,7]
    if variant in (9,10): mask=[8,9,10,11]
    lm=-3 if variant%4<2 else -1
    mag=10.**rng.permutation(np.r_[lm,lm+3,rng.uniform(lm,lm+3,2)])
    phases=rng.uniform(-np.pi/3,0,4)
    if variant in (3,4,5,6,9,10): phases=np.array([0,-1.,-.25,-.75])*np.pi/3
    return factors,mask,mag*np.exp(1j*phases)

def model(k,label,variant):
    factors,mask,z=params(variant)
    rho=factors*np.array([1/k,1,4 if label&1 else 1,1,7 if label&2 else 1,1,1/k])
    if k==8.7 and variant==0 and label&2: rho[4]=1.04/.15
    return dict(k=k,label=label,variant=variant,mask=mask,z=z,rho=rho,kind='model')

def record(n,m,profile=None):
    rho=m['rho']
    s=1/rho if profile is None else profile
    Z,err,bal,steps=mapping(n,s,m['z'],m['mask'])
    v=Z[1,0]/(1+Z[1,1]/RIN)
    c=Z[0,0]-Z[0,1]*v/RIN
    return dict(**m,n=n,Z=Z,open=Z[1,0],loaded=v,compliance=c,err=err,bal=bal,steps=steps)

def controls(n,k):
    # Same ports across controls within a (k,n) group. Symmetric y-footprints.
    b=model(k,0,1); b['rho']=np.array([1/k,1,1,1,1,1,1/k]); b['mask']=np.array([7,9,11,0])
    for name,j in [('ref0',[1,1,1]),('ref1',[4,1,1]),('ref2',[1,1,7]),
                   ('swap',[1,4,1]),('twice',[4,1,4]),('cancel',[1.5,1,.5]),
                   ('extra',[4,1,7]),('offband',[2.5,1,1])]:
        m=dict(b,kind=name,label=-1)
        m['rho']=b['rho'].copy()
        m['rho'][2:5]=j
        yield record(n,m)
    for name in ('mirrorLo','mirrorHi','severe','partial'):
        s=np.tile(1/b['rho'][:,None],(1,n))
        if name=='severe':
            s[3,:15*n//16]=1/200
        if name=='partial':
            s[3,:n//4]=1/10
        if name=='mirrorLo':
            s[2,:n//2]=1/20
        if name=='mirrorHi':
            s[2,n//2:]=1/20
        yield record(n,dict(b,kind=name,label=-1),s)

def summary(data):
    out={}
    m=data['kind']=='model'
    for key in ('err','bal','steps'): out['max_'+key]=float(data[key].max())
    out['max_reciprocity']=float(abs(data['Z'][:,0,1]-data['Z'][:,1,0]).max())
    out['max_compliance_modulus']=float(abs(data['compliance']).max())
    out['max_open_loaded_modulus']=float(abs(data['open']-data['loaded']).max())
    out['grid']={}
    v=data['loaded']
    for n in np.unique(data['n']):
        select=data['n']==n
        out['grid'][int(n)]={'cells':int(24*n**3),'model':int((select&m).sum()),'other':int((select&~m).sum())}
    keys=['k','label','variant','kind']
    lookup={tuple([data['n'][j]]+[data[x][j] for x in keys]):j for j in range(len(v))}
    assert len(lookup)==len(v)
    out['coarse_to_fine']=[]
    for n in (16,32,64):
        for kind in ('model','other'):
            pairs=[(lookup[(n,*k)],j) for (nf,*k),j in lookup.items()
                   if nf==2*n and (data['kind'][j]=='model')==(kind=='model') and (n,*k) in lookup]
            if not pairs: continue
            a,b=np.array(pairs).T
            out['coarse_to_fine'].append(dict(coarse=n,fine=2*n,kind=kind,pairs=len(a),
                max_delta_abs=float(abs(v[a]-v[b]).max()),max_relative=float(abs((v[a]-v[b])/v[b]).max())))
    out['examples']=[]
    for low,high in [('ref0','cancel'),('ref1','swap'),('ref2','twice'),('mirrorLo','mirrorHi')]:
        a=data['kind']==low; b=data['kind']==high
        out['examples'].append(dict(pair=[low,high],max_loaded_delta=float(abs(v[a]-v[b]).max()),
           max_Z_delta=float(abs(data['Z'][a]-data['Z'][b]).max())))
    for k in KS:
        rows=(data['k']==k)&(data['n']==64)&~m
        out[f'control_{k:g}']={j:float(a.real) for j,a in zip(data['kind'][rows],v[rows])}
    out['open_error_vs_axial']={str(k):float(abs(data['open'][a]-data['rho'][a]@LENGTHS).max()) for k in KS for a in [m&(data['k']==k)]}
    return out

def run():
    if not __debug__: raise RuntimeError('Do not use optimized Python.')
    rows=[]
    t=time.perf_counter()
    for n,count in [(16,64),(32,64),(64,12),(128,1)]:
        for k in KS:
            for code in range(4):
                for j in range(count):
                    rows.append(record(n,model(k,code,j)))
            if n<=64: rows.extend(controls(n,k))
        print(n,len(rows),time.perf_counter()-t,flush=True)
    data={key:np.array([r[key] for r in rows]) for key in rows[0]}
    path=ROOT/'scans.npz'
    np.savez_compressed(path,**data)
    result=summary(data)
    (ROOT/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__': run()

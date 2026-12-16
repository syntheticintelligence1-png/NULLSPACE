"""Two independent 3D body maps coupled by terminals in a differential guard."""
from fv import *
from run import RIN,KS,model,record
import json,csv

def solve(A,B,Rb,leak):
    # Four node equations in a floating pair of test bodies at ΔV = 1.
    # Nodes [top A, bottom A, bottom B, top B]. Top voltages through 1000 each.
    # Direct fixture leakage from the + rail to shield (the negative source rail).
    i=np.array([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[1,0,0,0],[0,0,0,1]],float)
    y=np.stack([1/A, np.full_like(A,1/Rb),1/B,np.full_like(A,.001),np.full_like(A,.001)],axis=1)
    K=np.einsum('ji,bj,jk->bik',i,y,i)
    rhs=np.tile(np.array([.001,0,0,0]),(len(A),1))
    x=np.linalg.solve(K,rhs[:,:,None])[:,:,0]
    from_source=(1-x[:,0])*.001
    through_bridge=(x[:,1]-x[:,2])/Rb
    assert abs(from_source-through_bridge).max()<1.e-14
    y_series=1/(Rb+2000+A+B)
    assert abs(from_source-y_series).max()<1.e-14
    assert abs(y_series).min()>1/(Rb+6500)
    assert y_series.real.min()>1/(Rb+6500)
    return from_source+leak

def guard():
    D=dict(np.load(ROOT/'scans.npz'))
    # Pair each in-model sample with a distinct variant at the same n and k
    # plus an all-large-contact corner using the most resistive reference state.
    m=D['kind']=='model'
    corners=[]
    for k in KS:
        a=model(k,3,4)
        a['z']=np.full(4,100.+0j)
        corners.append(record(64,a))
    index=np.flatnonzero(m)
    group=np.empty(len(D['n']),int)
    for n in np.unique(D['n']):
        for k in KS:
            sel=np.flatnonzero(m&(D['n']==n)&(D['k']==k))
            group[sel]=np.roll(sel,7)
    ids=group[index]
    out=[]
    with open(ROOT/'bridge.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['sense','Rb','source_leakage','A','B','y_real','y_imag'])
        for mode in ('open','finite'):
            def pick(db):
                return db['Z'][...,0,0] if mode=='open' else db['compliance']
            a=pick(D)
            c=np.array([pick(x) for x in corners])
            assert np.abs(c.imag).max()<1e-15
            ca=np.r_[a[index],c]; cb=np.r_[a[ids],c]
            assert max(abs(ca).max(),abs(cb).max())<2250 and min(ca.real.min(),cb.real.min())>0
            refs=[(j,t) for j,t in zip(index,ids)]+[(f'corner{k:g}',)*2 for k in KS]
            for Rb in [1.e4,1.e8]:
                for leak in [0.,1.e-7]:
                    y=solve(ca,cb,Rb,leak)
                    for v,(i,j) in zip(y,refs):
                        w.writerow([mode,int(Rb),leak,i,j,v.real,v.imag])
                    out.append(dict(mode=mode,Rb=Rb,leak=leak,count=len(ca),maxZ=float(abs(ca).max()),
                        min_abs=float(abs(y).min()),max_abs=float(abs(y).max()),min_real=float(y.real.min()),
                        bound_ignoring_real_leak=1/(Rb+6500),corner_k1_real=float(y[-len(KS)].real)))
    print(json.dumps(out,indent=2))
    (ROOT/'bridge.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use unoptimized Python')
    guard()

"""Exact first overlap for the continuous convex OUTER tubes.
The physical signal family is narrower. See collisions.py for actual networks.
"""
from fractions import Fraction as Q
from math import isqrt,lcm,log10
import json
import sys
import numpy as np
from decide import HERE,Cuts,PPB

def matrices(A,C,h,j):
    V=np.vstack([A['Y'][h],-A['Y'][j]]).astype(object)
    D=(np.vstack([A['E'][h],A['E'][j]])+1).astype(object)
    U=np.r_[C.signal[h],C.signal[j]].astype(object)
    return V,D,U

def propose(A,C,h,j):
    # The approximate witnesses indicate the active face. Solve that
    # face's stationarity system over Q. All results are checked below.
    from sympy import Matrix
    V,D,U=matrices(A,C,h,j)
    M=np.stack([U,np.r_[np.ones(4,dtype=int),-np.ones(4,dtype=int)]])
    w=C.W[(C.h==h)&(C.j==j)][0]
    ind=[0,2,3,4]
    for _ in range(3):
        F=(V-D*np.sign(w)[None,:])[:,w!=0]
        t=M[:,ind]
        J=F[ind]@F[ind].T
        L=np.block([[J,t.T],[t,np.zeros((2,2),dtype=object)]])
        sol=Matrix(L.tolist()).inv()[:,4]
        z=np.zeros(8,dtype=object)
        den=lcm(*[int(v.q) for v in sol])
        z[ind]=[int(v*den) for v in list(sol)[:4]]
        p=z@V
        w=np.sign(p)*np.maximum(abs(p)-z@D,0)
    return dict(pair=[h,j],z=z.tolist())

def exact_pair(A,C,record):
    h,j=record['pair']
    assert type(h)==type(j)==int and 0<=h<j<97
    weights=record['z']
    assert len(weights)==8 and all(type(n)==int and n>=0 for n in weights)
    assert sum(weights[:4])==sum(weights[4:])>0
    z=np.array(weights,dtype=object)
    V,D,U=matrices(A,C,h,j)
    # Primal witness. Normalizing z by either half's mass gives convex weights.
    center=z@V
    w=np.sign(center)*np.maximum(abs(center)-z@D,0)
    d=int(z@U); n=int(w@w)
    assert d>0 and n>0
    # Dual witness. Strict separation at every smaller radius.
    support=V@w-D@abs(w)
    assert np.min(d*(support[:4,None]+support[None,4:])-n*(U[:4,None]+U[None,4:]))>=0
    return Q(n,d*d)

def check_others(C,exact,skip):
    ix=[k for k,p in enumerate(zip(C.h,C.j)) if p not in skip]
    assert len(ix)+len(skip)==4656
    (H,R,S),(J,T,U)=C.support
    sg=np.sign(H[:,0]-J[:,0])
    sq=np.einsum('ij,ij->i',C.W,C.W)
    low=PPB
    for i in range(4):
        for j in range(4):
            gap=(H[:,i]-J[:,j])*sg-R[:,i]-T[:,j]-2*C.l1
            assert gap[ix].min()>0
            for x,t,n in zip(gap[ix],(S[:,i]+U[:,j])[ix],sq[ix]):
                den=int(t)**2*int(n)
                low=min(low,isqrt(((PPB*int(x))**2-1)//den))
    assert Q(low,PPB)**2>exact
    return low

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Checks require normal Python')
    A=dict(np.load(HERE/'atlas.npz'))
    C=Cuts(A,np.load(HERE/'directions.npz')['rms'])
    path=HERE/'outer_pair.json'
    if '--propose' in sys.argv:
        path.write_text(json.dumps([propose(A,C,h,h+16) for h in [54,55,58,59]]))
    records=json.loads(path.read_text())
    radii={exact_pair(A,C,r) for r in records}
    assert len(radii)==1
    exact=next(iter(radii))
    skip={tuple(r['pair']) for r in records}
    print('Other pairs strictly separated through ppb',check_others(C,exact,skip))
    print('Bottleneck pairs',sorted(skip))
    print('Exact squared relative RMS radius for first overlap of continuous outer tubes',exact)
    print('Approximate radius',float(exact)**.5,'dB',-10*log10(float(exact)))

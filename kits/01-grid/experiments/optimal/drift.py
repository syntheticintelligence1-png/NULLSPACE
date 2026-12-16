"""Sufficient robust bound under simultaneous relative resistor tolerances.
Run after the n=20 search in the n20 directory. All pass/fail tests are exact.
"""
from fractions import Fraction as F
import json
import numpy as np
edges=[tuple(map(int,line.split())) for line in open('edges.txt')]
fields=[list(map(int,line.split())) for line in open('fields.txt')]
den=list(map(int,open('den.txt')))
rim=[a for a in range(400) if a%20 in (0,19) or a//20 in (0,19)]
assert len(edges)==760
data=json.load(open('results.json'))
results={}
def certify(Q,tol,noise):
    sig=[]; base=[]
    for a,b in Q:
        x=[p[rim.index(a)]-p[rim.index(b)] for p in fields]
        load=[0]*400
        for (i,j),c in zip(edges,x):load[i]+=c;load[j]-=c
        q=load[a]
        assert q>0 and all(v==q*((j==a)-(j==b)) for j,v in enumerate(load))
        r=F(sum(c*c for c in x),q*q)
        base.append(float(r))
        sig.append([r+F(c*c,d) for c,d in zip(x,den)])
    # Lower bound for the gap of two uncertainty intervals.
    S=10**14
    lo=np.array([[int((z*(1-tol)-noise)*S) for z in col] for col in sig],dtype=np.int64)
    hi=np.array([[int((z*(1+tol)+noise)*S)+1 for z in col] for col in sig],dtype=np.int64)
    assert lo.min()>0
    ds=np.maximum.reduce([np.maximum(a[:,None]-b[None,:],a[None,:]-b[:,None]) for a,b in zip(lo,hi)])
    np.fill_diagonal(ds,10**18)
    return dict(intact_ohms=base,min_certified_gap_microohm=float(ds.min())*1e6/S)
for scheme in ['reference_3','reference_4','optimal_3','optimal_4']:
    q=data[scheme]
    if 'best' in q:q=q['best']
    Q=q['pairs']
    margins=[]
    for err in [0,1,10,50,100]:
        noise=F(err,10**6)
        lo,hi=-1,100000
        while hi-lo>1:
            mid=(hi+lo)//2
            if certify(Q,F(mid,10**9),noise)['min_certified_gap_microohm']>0:lo=mid
            else:hi=mid
        margins.append([err,None if lo<0 else lo/1000])
    results[scheme]={'pairs':Q,'intact_ohms':certify(Q,0,0)['intact_ohms'],'noise_uohm_and_certified_resistance_tolerance_ppm':margins}
print(json.dumps(results,indent=2))

"""All-drive relative ambiguity for the exact stored complex transfer matrices.
This certifies a property of finite arrays. No PDE discretization error claim.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from pathlib import Path
import csv,numpy as np
from scipy.linalg import eigh
from math import isqrt
BASE=Path(__file__).resolve().parent
S=10**12

def exact(P,Q):
    # All finite binary64 values share this denominator, with no rounding.
    items=[v.as_integer_ratio() for A in (P,Q) for C in (A.real,A.imag) for v in C.flat]
    den=max(d for a,d in items)
    z=np.array([a*(den//d) for a,d in items],dtype=object).reshape(2,2,20,20)
    # Balanced basis and exact output projection (20*I - ones).
    z=z[:,:,:,:-1]-z[:,:,:,-1:]
    z=20*z-z.sum(axis=2,keepdims=True)
    return z[0]+z[1],z[0]-z[1]

def gram(M):
    r,i=M
    return np.stack([r.T@r+i.T@i, r.T@i-i.T@r])

def pd(M):
    # Fraction-free elimination on Gaussian integers. Successive leading minors.
    r,i=M
    assert (r==r.T).all() and (i==-i.T).all()
    prev=1
    while len(r):
        p=r[0,0]
        if p<=0: return False
        a,b=r[1:,:1],i[1:,:1]
        rr=p*r[1:,1:]-a*a.T-b*b.T
        ii=p*i[1:,1:]-b*a.T+a*b.T
        r,i=rr//prev,ii//prev
        assert (prev*r==rr).all() and (prev*i==ii).all()
        prev=p
    return True

def test(P,Q):
    per,dim=exact(P,Q)
    A,B=gram(per),gram(dim)
    # Floating proposal only. Arithmetic below verifies a 2-sided interval.
    def approx(x): return x[0].astype(float)+1j*x[1].astype(float)
    lam,v=eigh(approx(B),approx(A),subset_by_index=[18,18])
    x=v[:,0]/np.max(abs(v))
    xr,xi=[np.rint(w*10**11).astype(np.int64).astype(object) for w in (x.real,x.imag)]
    def length(M):
        r,i=M
        return int(((r@xr-i@xi)**2+(r@xi+i@xr)**2).sum())
    num=length(dim); den=length(per)
    # 2*(||Ax||²+||Bx||²) = ||(A+B)x||²+||(A-B)x||²
    lo=isqrt(S*S*num//(num+den))
    hi=int(np.sqrt(lam[0])*S)+3
    assert pd(hi*hi*A-S*S*B)
    assert 0<lo<hi and (hi-lo)/lo<1e-5
    return lo,hi

def main():
    assert __debug__
    data=np.load(BASE.parent/'truth/operators.npz')
    rows=[]
    for h in np.flatnonzero(data['label']=='H'):
        i=h+1
        assert data['label'][i]=='I'
        assert all(np.array_equal(data[k][i],data[k][h]) for k in ('body','location','volume','z'))
        for f,hz in enumerate(data['freq']):
            lo,hi=test(data['R'][h,f],data['R'][i,f])
            rows.append([int(data['body'][h]),data['location'][h],int(data['volume'][h]),hz,lo,hi])
    with (BASE/'pairs.csv').open('w') as fp:
        w=csv.writer(fp);w.writerow(['body','location','mL','Hz','lower_1e-12','upper_1e-12']);w.writerows(rows)
    print(len(rows),'complex all-drive intervals verified on binary64 arrays')
    for loc in ['cortical','deep']:
        for ml in [10,20,30]:
            z=np.array([r[-2:] for r in rows if r[1]==loc and r[2]==ml]).reshape(-1,2,2).max(1)/S
            print(loc,ml,'min-max',z.min(),z.max(),'max interval width',np.max(z[:,1]-z[:,0]),'dB',-20*np.log10([z.max(),z.min()]),'blocked 50/60/70',[int((z[:,1]<=10**(-db/20)).sum()) for db in [50,60,70]])
if __name__=='__main__': main()

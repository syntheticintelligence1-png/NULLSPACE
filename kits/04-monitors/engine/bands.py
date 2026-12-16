"""Exact offline enclosures and streaming decoder for encoded four-terminal monitors."""
import numpy as np
from fractions import Fraction as Q
from math import ceil,floor,log10
from pathlib import Path
import json, csv
HERE=Path(__file__).resolve().parent
TICKS=100
FIXED=Q('0.100')
ALPHA=Q('0.001')
SELF=2250
K=(Q(1),Q(3),Q(8),Q('8.7'),Q(28))
PENALTY=Q('0.387')
BASIC=(Q('3.584'),Q('2.912'))
TIGHT=(Q('2.646'),Q('1.240'))
def ppb(db):
    if type(db)!=int or db<20 or db>160: raise ValueError('unsupported level')
    lo,hi=-1,10**9
    while hi-lo>1:
        t=(hi+lo)//2
        if (t**20)*(10**db)>=10**180: hi=t
        else:lo=t
    return Q(hi,10**9)

def disk(k,j,p=0,*,cap=None):
    k=Q(str(k))
    if k<1 or j not in range(4): raise ValueError('outside table')
    neg,pos=(BASIC if k!=1 else TIGHT) if cap is None else cap
    R=22+2/k+12*j
    return Q('.95')*R-neg/k-p,Q('1.05')*R+pos/k

def analog(k,j,load=100000,p=0,*,cap=None):
    l,u=disk(k,j,p,cap=cap)
    assert 0<l<u<70 and load>=100000
    m=(l+u)/2
    d=m*Q(SELF,load+SELF)
    return l-d-ALPHA*u-FIXED,u+ALPHA*u+FIXED,(1+ALPHA)*u

def enclose(k,db,load=100000,p=0,*,cap=None):
    eps=ppb(db)
    sides=[analog(k,j,load,p,cap=cap) for j in range(4)]
    return np.array([(ceil(TICKS*(l-eps*s)),floor(TICKS*(h+eps*s))) for l,h,s in sides],dtype=np.int64)

def radius(k,load=100000,p=0,*,cap=None):
    a=[analog(k,j,load,p,cap=cap) for j in range(4)]
    return min(((u-h)/(s+t),j,i) for j,(l,h,s) in enumerate(a) for i,(u,v,t) in enumerate(a) if i>j)

def exact_tick_radius(k,load=100000,p=0):
    a=[analog(k,j,load,p) for j in range(4)]
    r=[]
    for j,(l,h,s) in enumerate(a):
        for i,(u,v,t) in enumerate(a):
            if i<=j:continue
            x=(s*u+t*h)/(s+t)
            for n in (floor(x*TICKS),ceil(x*TICKS)):
                y=Q(n,TICKS)
                r.append((max(Q(0),(u-y)/t,(y-v)/t,(l-y)/s,(y-h)/s),j,i,n))
    return min(r)

def compile_rule(k,db,load=100000,p=0,*,single=False):
    if not __debug__:raise RuntimeError('checks disabled')
    if Q(str(k)) not in K+(Q('3.132'),) or p<0 or load<100000:raise ValueError()
    if Q(str(k))==Q('3.132') and p<PENALTY:raise ValueError('silicon penalty')
    b=enclose(k,db,load,p)
    if single:b=b[:3]
    def decode(y,*,contract=False,guard_pass=False,limit=None):
        if contract is not True or not isinstance(y,np.ndarray) or y.ndim!=1 or y.dtype!=np.int64 or not y.size:return 'INVALID',None
        if guard_pass is not True:return 'GUARD',None
        if limit is not None and (type(limit)!=int or limit<0):return 'INVALID',None
        if y.min() < -10000 or y.max()>10000:return 'OVER_RANGE',None
        ok=(y[:,None]>=b[:,0]) & (y[:,None]<=b[:,1])
        counts=ok.sum(axis=1)
        if counts.min()==0:return 'REJECT',None
        if limit is not None:
            need=int((~ok[:,0]).sum())
            if need>limit:return 'REJECT',None
            if need==limit:counts[ok[:,0]]=1
        if counts.max()>1:return 'AMBIGUOUS',None
        return 'UNIQUE',ok.argmax(axis=1)
    return decode

def guarded_power(bits,measurements,*,valid=False):
    if valid is not True or type(bits)!=int or bits<0:return False
    return isinstance(measurements,np.ndarray) and measurements.dtype==np.int64 and measurements.shape==(bits,) and bool(np.all((measurements>=-5000)&(measurements<=30000)))

def schedule(M):
    if type(M)!=int or M<1:raise ValueError()
    return ((np.arange(M,dtype=np.uint64)[None,:] >> np.arange((M-1).bit_length(),dtype=np.uint64)[:,None])&1).astype(np.int8)

def verify():
    assert __debug__
    assert Q('2.1')*Q(29,3)*Q('.32')+63+Q(6400,3)<SELF
    assert Q('2.1')*Q(16,3)*Q('.32')<=BASIC[0]
    assert Q('2.1')*Q(13,3)*Q('.32')<=BASIC[1]
    assert (Q(3,10**5)+Q(5,10**6))*16500 < 1
    data=[]
    for k in K+(Q('3.132'),):
        p=PENALTY if k==Q('3.132') else Q(0)
        for load in [100000,10**8]:
            r,j,i=radius(k,load,p)
            t,k0,k1,y=exact_tick_radius(k,load,p)
            assert t>=r
            T=dict(k=float(k),silicon=float(p),Rin=load,
                first_overlap=str(r),first_pair=[j,i],first_db=-20*log10(r) if r>0 else None,
                tick_overlap=str(t),tick_pair=[k0,k1],tick=y,tick_db=-20*log10(t) if t>0 else None)
            for db in [40,45,50,55,60]:
                b=enclose(k,db,load,p)
                assert np.all(b[:,0]<=b[:,1])
                T[str(db)]=b.tolist()
                assert (np.min(b[1:,0]-b[:-1,1])>0)==(ppb(db)<t)
            data.append(T)
            print(T['k'],load,round(T['first_db'],5) if r>0 else 'overlap',T['50'])
    for m in [1,2,4,64,256,1024,4096,65536]:
        x=schedule(m)
        assert x.shape==((m-1).bit_length(),m)
        assert np.array_equal((2**np.arange(len(x)))@x,np.arange(m))
    (HERE/'bands.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':verify()

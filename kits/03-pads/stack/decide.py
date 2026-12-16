"""Deterministic fixed-point strip tests. Requires an external model contract."""
from math import isqrt
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
PPB = 10**9
FULL = 40_000_000

def ceilroot(x):
    k=isqrt(int(x))
    return k+(k*k<x)

def db_upper(db):
    """Smallest integer >= 1e9 * 10^(-db/20). No floating dB comparisons."""
    if type(db)!=int or not 40<=db<=180: raise ValueError('dB out of supported range')
    a,b=0,PPB
    while b-a>1:
        k=(a+b)//2
        if k**20*10**db >= PPB**20: b=k
        else: a=k
    return b

def root_rows(V):
    r=np.einsum('...i,...i->...',V,V)
    return np.array([ceilroot(x) for x in r.flat],dtype=np.int64).reshape(r.shape)

class Cuts:
    """Offline exact support computation. Verify inputs before any int64 products."""
    def __init__(self,atlas,W):
        if not __debug__: raise RuntimeError("Do not disable the checks.")
        Y,E=atlas['Y'],atlas['E']
        assert Y.shape==E.shape==(97,4,336) and W.shape==(4656,336)
        assert Y.dtype==E.dtype==W.dtype==np.int64
        assert -FULL<=Y.min() and Y.max()<=FULL and 0<=E.min() and E.max()<=FULL
        assert (abs(Y)+E).max()<FULL
        assert -20_000_000<=W.min() and W.max()<=20_000_000
        self.l1=abs(W).sum(axis=1)
        assert 0<self.l1.min() and self.l1.max()<=20_000_000
        self.W=W
        self.l2=root_rows(W)
        self.signal=root_rows(Y)+root_rows(E)
        self.h,self.j=np.triu_indices(len(Y),1)
        self.support=[]
        for ix in [self.h,self.j]:
            V=np.stack([np.einsum('ij,ij->i',W,Y[ix,k]) for k in range(4)],axis=1)
            R=np.stack([np.einsum('ij,ij->i',abs(W),E[ix,k]) for k in range(4)],axis=1)
            self.support.append((V,R,self.signal[ix]))
        self.labels=atlas['label']
        self.sites=atlas['site']

    def limits(self,mode,ppb):
        if type(ppb)!=int or not 0<=ppb<=PPB//100: raise ValueError("Unsupported radius")
        bounds=[]
        for V,R,S in self.support:
            if mode=='rms':
                allowance=((S*ppb+PPB-1)//PPB)*self.l2[:,None]
            elif mode=='peak':
                allowance=((FULL*ppb+PPB-1)//PPB)*self.l1[:,None]
            else: raise ValueError(mode)
            B=R+allowance+self.l1[:,None] # one tick/channel conversion error
            bounds.append(((V-B).min(axis=1),(V+B).max(axis=1)))
        return tuple(bounds)

    def gap(self,mode,ppb):
        (a,b),(c,d)=self.limits(mode,ppb)
        return np.maximum(a-d,c-b)

    def threshold(self,mode):
        # Largest ppb for which every pair separates by its assigned test.
        l,r=0,PPB//100
        if self.gap(mode,l).min()<=0: return None
        if self.gap(mode,r).min()>0:return r
        while r-l>1:
            x=(l+r)//2
            if self.gap(mode,x).min()>0: l=x
            else: r=x
        return l

    def rule(self,mode,db):
        (a,b),(c,d)=self.limits(mode,db_upper(db))
        def keep(y,*,contract=False):
            if contract is not True: return ()
            if not isinstance(y,np.ndarray) or y.shape!=(336,) or y.dtype!=np.int64: return ()
            if y.min() < -100_000_000 or y.max()>100_000_000: return ()
            x=self.W@y
            ok=np.ones(97,dtype=bool)
            ok[self.h[(x<a)|(x>b)]]=False
            ok[self.j[(x<c)|(x>d)]]=False
            return tuple(map(int,np.flatnonzero(ok)))
        return keep

    def verdict(self,survivors):
        if not survivors: return ('INDETERMINATE',())
        classes={str(self.labels[k]) for k in survivors}
        if len(classes)!=1: return ('INDETERMINATE',())
        label=next(iter(classes))
        boxes=tuple(tuple(map(int,self.sites[k])) for k in survivors if k!=0)
        return (label,boxes)

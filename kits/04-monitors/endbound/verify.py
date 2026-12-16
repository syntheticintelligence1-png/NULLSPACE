"""Two-polarity spectral bounds for split Kelvin end-face access.
No mesh samples are treated as continuum maxima. Every check is rational.
"""
from fractions import Fraction as Q
import math
import numpy as np


def atan_pair(d):
    s=lambda n:sum(Q((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(n))
    return s(14),s(15)

# Machin's identity and alternating tails.
L,U=atan_pair(5)
a,b=atan_pair(239)
pi=Q(3141592653589793,10**15)
assert pi<16*L-4*b and 16*U-4*a<pi+Q(1,10**15)

def cos_grid(j,n):
    # Reduce to [0,pi]. Error from pi plus the degree-22 Taylor remainder < 1e-9.
    j=j%(2*n)
    t=pi*min(j,2*n-j)/n
    assert (pi+Q(1,10**15))**23/math.factorial(23)+Q(1,10**15)<Q(1,10**9)
    return sum((-1)**k*t**(2*k)/math.factorial(2*k) for k in range(12))

def spectral(s):
    # coth(π√s)/(π√s), upper enclosure by monotonicity
    r=pi*math.isqrt(s*10**20)/10**10
    e=sum((2*r)**j/math.factorial(j) for j in range(41))
    return (1+2/(e-1))/r

W,H,M=10**6,10**6,10**5
def certify(both,target,n=64,r=3):
    # both=0 is the common polarity. both=1 is opposing polarity.
    pq=[(p,q) for p in range(r) for q in range(r) if 0<p*p+q*q<r*r]
    tail=math.ceil(W*spectral(r*r))
    w=np.array([(math.ceil(W*spectral(p*p+q*q))-tail)*(1+(p>0))*(1+(q>0)) for p,q in pq],dtype=np.int64)
    par=np.array([(-1)**(p+both) for p,q in pq],dtype=np.int64)
    # Integrate hat capacities as repeated nodes [corner 1, edge 2, interior 4].
    c={j:cos_grid(j,n) for j in range((r-1)*n+1)}
    def nodes(m):return [0]+[i for i in range(1,m) for _ in range(2)]+[m]
    cols=[(i,j) for i in nodes(3*n//8) for j in nodes(n)]
    assert len(cols)==3*n*n//2 and len(cols)%4==0
    cap=len(cols)//4
    # Truncating the grid product incurs at most two units in H.
    vals={(i,j):round(H*c[i]*c[j]) for i in range((r-1)*n+1) for j in range((r-1)*n+1)}
    B=np.array([[vals[i*p,j*q] for i,j in cols] for p,q in pq],dtype=np.int64)
    # Linear interpolation error in each coordinate <= pi² k²/(8 n²) < 10k²/(8 n²).
    err=np.array([2+math.ceil(Q(H*10*(p*p+q*q),8*n*n)) for p,q in pq],dtype=np.int64)
    assert H+1>=np.max(abs(B))
    assert w.min()>0 and 2*M*int(sum(w))*(H+1+int(err.max()))<2**63
    def score(u):
        # Upper support in units 1/H. Corner and edge repeated-node capacities exact.
        v=[]
        for d in (u,u*par):
            a=d@B
            v.append(sum(map(int,np.partition(a,-cap)[-cap:])))
        return Q(sum(v)+2*cap*int(abs(u)@err),2*cap*H)
    unit=np.eye(len(pq),dtype=np.int64)
    lo=np.array([max(-M,-math.ceil(M*score(-k))) for k in unit])
    hi=np.array([min(M,math.ceil(M*score(k))) for k in unit])
    # Reflect all y if necessary, then x with overall sign reset in opposing case.
    lo[pq.index((0,1))]=0
    if not both:lo[pq.index((1,0))]=0
    stop=target*W*M*M-tail*Q(13+3*both,3)*M*M
    count=0
    queue=[(lo,hi)]
    best=0
    while queue:
        u,v=queue.pop()
        count+=1
        assert np.all(u>=-M) and np.all(v<=M) and np.all(u<=v)
        # u v are scaled by M. Every product and partial sum below fits signed i64.
        assert 4*int(sum(w))*M**2<2**63
        top=M*score(w*(u+v))-int(w@(u*v))
        if top<=stop:
            best=max(best,top)
            continue
        j=np.argmax(w*(v-u)**2)
        h=(u[j]+v[j])//2
        if h==u[j] or count>100000:
            print('unresolved',both,u,v,'bound',float((top-stop)/W/M**2+target),count)
            return False
        left=v.copy();right=u.copy();left[j]=right[j]=h
        queue.extend([(u,left),(right,v)])
    print(['common','opposed'][both],'target',target,'boxes',count,'max upper',float((best-stop)/W/M**2+target),'PASS')
    return True

def lower_trial():
    # Plateau trace with linear ramp on the gap. Each occurrence of pi below
    # is rounded towards the safe side by a rational enclosure.
    E=Q(0)
    m=23
    for n in range(1,m+1):
        a=16*(abs(cos_grid(3*n,8)-cos_grid(5*n,8))+Q(2,10**9))/(n*pi)**2
        E+=a*a*(n*(pi+Q(1,10**15)))**2*spectral(n*n)/2
    E+=512*pi**(-3)*Q(1004,1000)/(2*m**2)
    assert pi*spectral(1)<Q(1004,1000) and spectral(1)<Q(32,100)
    assert E<Q(25,8)
    print('plateau trial energy upper',float(E),'certified lower',Q(8,25),'PASS')
    low=-2*Q(126,100)*Q(105,100)
    high=2*(Q(88,100)*Q(105,100)-Q(32,100)*Q(95,100))
    assert low==Q(-2646,1000) and high==Q(124,100)
    print('disk endpoints',low,high,'center',(high+low)/2,'radius',(high-low)/2)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')

    assert certify(1,Q(126,100))
    assert certify(0,Q(88,100))
    lower_trial()

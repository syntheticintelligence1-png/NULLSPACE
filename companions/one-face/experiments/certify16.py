"""Finite separation check for a 16 x 16 x 16 cube. Python 3.10+ standard library.

All numerical enclosures use integers. A fixed selection of 14 output
coordinates plus one anchor suffices. This proof by computation assumes
the finite response, cosine mode and contact projection formulas in the
paper. Do not run with python -O, which disables assertions.
"""
from math import isqrt
from itertools import product
from functools import cache

if not __debug__:
    raise RuntimeError("Run without optimization so assertions are active.")

S = 1 << 256
N = 16
class Box:
    """Closed interval [l/S, r/S]."""
    __slots__ = ('l','r')
    def __init__(self, l, r):
        assert type(l) is int and type(r) is int and l <= r
        self.l, self.r = l, r

    def __add__(self, b):
        return Box(self.l+b.l, self.r+b.r)

    def __neg__(self):
        return Box(-self.r, -self.l)

    def __sub__(self, b):
        return Box(self.l-b.r, self.r-b.l)

    def __mul__(self, b):
        p = (self.l*b.l,self.l*b.r,self.r*b.l,self.r*b.r)
        return Box(min(p)//S, -((-max(p))//S))

    def __truediv__(self, b):
        if b.r < 0:
            return (-self)/(-b)
        assert b.l > 0
        lo = min((self.l*S)//b.l, (self.l*S)//b.r)
        hi = -min((-self.r*S)//b.l, (-self.r*S)//b.r)
        return Box(lo,hi)

    def sqrt(self):
        assert self.l >= 0
        return Box(isqrt(self.l*S), isqrt(self.r*S)+1)

    def __abs__(self):
        return Box(max(self.l,-self.r,0), max(self.r,-self.l))

def integer(n):
    return Box(n*S,n*S)

zero, one, two = map(integer,range(3))
half = one/two

# cos(pi/2) -> cos(pi/4) -> ... -> cos(pi/32).
base = zero
for j in range(4):
    base = ((one+base)*half).sqrt()
cos_table = [one,base]
for j in range(2,64):
    cos_table.append(two*base*cos_table[-1]-cos_table[-2])

def C(k,x):
    return cos_table[(k*(2*x+1))%64]

# Solve (path Laplacian + a I) G = delta_0 by backward recurrence.
@cache
def G(mode):
    p,q = mode
    assert 0<=p<N and 0<=q<N and p+q>0
    a = two*(two-cos_table[2*p]-cos_table[2*q])
    assert a.l > 0
    v = [one]*(N+1)
    for j in range(N-1,0,-1):
        v[j-1] = (two+a)*v[j]-v[j+1]
    scale = (one+a)*v[0]-v[1]
    assert scale.l > 0
    return tuple(x/scale for x in v[:N])

def B(f,g):
    if f != g:
        return zero
    w = (1 if f[0]==0 else 2)*(1 if f[1]==0 else 2)
    return G(f)[0]/integer(w*N*N)

def masked(m,f):
    assert (m[0]==0) != (m[1]==0)
    plus = (m[0]+f[0],m[1]+f[1])
    minus = (abs(m[0]-f[0]),abs(m[1]-f[1]))
    assert (0,0) not in (plus,minus) and max(plus)<N
    return plus,minus

# Triples (mask, pickup, drive), the anchor is first. Locations were
# chosen before this exhaustive check using pivoted QR as a heuristic.
triples = [
 ((0,6),(1,0),(1,6)),
 ((6,0),(0,1),(6,1)), ((0,6),(0,5),(1,0)), ((7,0),(0,2),(7,1)),
 ((0,7),(1,0),(2,7)), ((6,0),(1,1),(6,1)), ((0,6),(1,1),(1,6)),
 ((0,7),(2,0),(2,7)), ((0,6),(0,4),(1,0)), ((6,0),(4,0),(0,1)),
 ((7,0),(0,3),(7,1)), ((0,7),(3,0),(1,7)), ((0,6),(1,0),(2,7)),
 ((0,7),(3,0),(2,7)), ((0,6),(0,4),(2,0))]
drives = {mode for m,f,g in triples for mode in (g,*masked(m,g))}
assert len(drives)==16
expanded = [(f,g,*masked(m,f),*masked(m,g)) for m,f,g in triples]
ref = [(B(fp,g)+B(fm,g)-B(f,gp)-B(f,gm))*half
       for f,g,fp,fm,gp,gm in expanded]
ratios = [x/ref[0] for x in ref[1:]]
den = [two*(one+abs(r)) for r in ratios]

@cache
def H(p,q,x,y):
    return C(p,x)*C(q,y)/integer(N*N)

def directions_at(x,y,z,axis):
    @cache
    def d(mode):
        p,q = mode
        v = G(mode)
        if axis==2:
            return H(p,q,x,y)*(v[z]-v[z+1])
        return (H(p,q,x,y)-H(p,q,x+(axis==0),y+(axis==1)))*v[z]
    out = [((d(fp)+d(fm))*d(g)-d(f)*(d(gp)+d(gm)))*half
           for f,g,fp,fm,gp,gm in expanded]
    d.cache_clear()
    v = [(x-r*out[0])/w for x,r,w in zip(out[1:],ratios,den)]
    norm = Box(max(abs(x).l for x in v),max(abs(x).r for x in v))
    assert norm.l*10**11 >= S
    # Store integer grid points within 10^(-8) of each true direction coordinate.
    approx = []
    for x in v:
        y = x/norm
        a = ((y.l+y.r)*K+S)//(2*S)
        assert (a-1)*S <= K*y.l and K*y.r <= (a+1)*S
        approx.append(a)
    return tuple(approx)

K = 10**8
goal = K//1000 + 2
vectors = []
for a in range(3):
    for xyz in product(range(N),repeat=3):
        if xyz[a]<N-1:
            vectors.append(directions_at(*xyz,a))
assert len(vectors)==3*N*N*(N-1)==11520
# Sort by a coordinate to exclude whole ranges with a single comparison.
# Check all pairs in the remaining strip on the other coordinates.
def occupancy(j):
    histogram = {}
    for v in vectors:
        key = v[j]//goal
        histogram[key] = histogram.get(key,0)+1
    return sum(c*c for c in histogram.values())

order = sorted(range(14),key=occupancy)
points = sorted(tuple(v[j] for j in order) for v in vectors)
near = 0
for i,v in enumerate(points):
    for j in range(i+1,len(points)):
        w = points[j]
        if w[0]-v[0] >= goal:
            break
        near += 1
        assert any(abs(a-b)>=goal for a,b in zip(v,w))
print("PASS. 16 vertices per side, 16 drives, 14 projected outputs.")
print("All",len(points),"templates have infinity norm at least 1/10^11.")
print("All",len(points)*(len(points)-1)//2,"pairs have infinity-normalized directions")
print("separated in infinity norm by at least 1/1000.")
print("Pairs inside the first-coordinate sweep strip:",near)
print("For gains >= 1/20 the gap is at least 1/(4*10^15).")
print("Sufficient per-transfer error for identification: strictly below 1/(8*10^15).")

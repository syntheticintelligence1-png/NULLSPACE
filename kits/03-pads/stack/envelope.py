"""Build a rationally enclosed 3-D stack response atlas. All calculations here
are integer or rational. The optimization that proposes cuts is separate.
"""
from fractions import Fraction as Q
from itertools import combinations
import numpy as np
from sympy import Matrix
from pathlib import Path


HERE = Path(__file__).resolve().parent
N = 4
SHEET = (1, 4, 8, 64)
VIA = (20, 18, 16)
BANDS = {'loss':(Q(1,20), Q(1,5)), 'shunt':(Q(5),Q(15))}
TAU = (Q(3,4),Q(5,4))
ETA = Q(1,1000)
RHO = Q(1,10000)  # additional bilinear error relative to actual circuit energies
TICK = 10**9
FS = 40_000_000  # .040 transfer-resistance units in 1e-9 ticks
# Directed fixed-point bounds on energy terms
DROP = 10**7

def ceil(q): return -((-q.numerator)//q.denominator)

def rational_bare():
    def node(x,y,z): return x + 4*y + 16*z
    edges = []
    for z,g in enumerate(SHEET):
        for y in range(N):
            for x in range(N):
                i = node(x,y,z)
                if x+1<N: edges.append((i,i+1,g))
                if y+1<N: edges.append((i,i+4,g))
    vias = {}
    for i in range(48):
        vias[len(edges)] = (i%4, i//4%4, i//16)
        edges.append((i,i+16,VIA[i//16]))
    B = np.zeros((len(edges),64), dtype=np.int64)
    for k,(i,j,g) in enumerate(edges): B[k,i], B[k,j] = 1,-1
    g = np.array([e[-1] for e in edges], dtype=np.int64)
    B = B[:,:-1] # grounded vertex 63
    A = B.T @ (g[:,None]*B)
    # fraction-free inverse with a single common denominator
    num,den = Matrix(A).to_DM().inv_den()
    X = np.array(num.to_Matrix().tolist(), dtype=object)
    X = np.array([[int(x) for x in row] for row in X],dtype=object)
    den = int(den)
    if den < 0: den = -den; X = -X
    assert den>0 and np.array_equal(A@X, den*np.eye(63,dtype=object))
    drive = []
    sense = []
    channels = []
    for a,b in combinations(range(16),2):
        if abs(a%4-b%4)+abs(a//4-b//4)!=1: continue
        d = np.zeros(63,dtype=int)
        d[a],d[b] = 1,-1
        drive.append(d)
        rest = [j for j in range(16) if j!=a and j!=b]
        for p in rest:
            q = np.zeros(63,dtype=int)
            q[rest] = -1
            q[p] += 14
            sense.append(q)
            channels.append((a,b,p))
    # All pairings share denominator T
    P = np.vstack([14*B,14*np.array(drive),sense]).astype(object)
    M = P@X@P.T
    T = den*196
    return g,vias,channels,M,T

def build(path=None):
    if not __debug__: raise RuntimeError("Checks require non-optimized Python.")
    g,vias,channels,M,T = rational_bare()
    m = len(g); n = len(channels)
    d = np.arange(m,m+24); i = d.repeat(14); q=np.arange(m+24,m+24+n)
    v0 = M[i,q]; R0 = M[i,i]+M[q,q]
    models = [('ok',None,(Q(1),Q(1)))]
    models += [(label,h,band) for label,band in BANDS.items() for h in vias]
    labels,sites,centers,radii = [],[],[],[]
    sums=[]
    for label,h,band in models:
        labels.append(label); sites.append(vias.get(h,(-1,-1,-1)))
        # Represent the no-defect case as identity on an arbitrary via.
        if h is None: h=next(iter(vias))
        gh = int(g[h]); r = Q(int(M[h,h]),T); p=gh*r
        assert 0<p<1
        bs = [-gh*(u-1)/(1+(u-1)*p) for u in band]
        D = M[:m,m:]
        H = M[:m,h,None]*M[h,None,m:]
        V = M[h,i]*M[h,q]
        W = M[h,i]**2 + M[h,q]**2
        corners = []; drops=[]; energies=[]
        for beta in bs:
            b,a = beta.numerator, beta.denominator*T
            den = a*T
            for tau in TAU:
                # Nearest integer corner, error strictly below one tick.
                den2 = den*tau.denominator
                top = (v0*a + b*V) * (TICK*tau.numerator)
                corners.append(np.array((top+den2//2)//den2,dtype=np.int64))
            dr = abs(D*a+b*H)
            # The via's contribution is maximized separately, using bare drops.
            dr[h,:] = abs(D[h,:])*a
            drops.append(np.array((dr*DROP+den-1)//den,dtype=np.int64))
            energies.append(np.array(((R0*a+W*b)*DROP+den-1)//den,dtype=np.int64))
        F = np.maximum(*drops)
        R = np.maximum(*energies)
        sums.append(R)
        # max_{u in band} g u / (1+(u-1)p)^2, attained at clipped critical point
        u = min(band[1], max(band[0], (1-p)/p))
        effg = gh*u/(1+(u-1)*p)**2
        weights = g.copy()
        weights[h] = ceil(effg)
        assert int(weights.sum())*int(F.max())**2 < (1<<63)
        first = np.sum(F[:,:24].repeat(14,axis=1)*F[:,24:]*weights[:,None],axis=0)
        radius = [ceil(TAU[1]*TICK*(ETA*Q(int(l),DROP**2)+
                      (ETA**2+RHO)/(1-ETA)*Q(int(t),2*DROP)))+1 for l,t in zip(first,R)]
        # tau-specific corner enclosures, c order (u0,s0),(u0,s1),(u1,s0),(u1,s1)
        er = [[ceil(Q(l-1)*tau/TAU[1])+1 for l in radius] for tau in TAU]
        centers.append(corners); radii.append(er+er)
    result = dict(Y=np.array(centers,dtype=np.int64), E=np.array(radii,dtype=np.int64),
                  S=np.array(sums),label=np.array(labels), site=np.array(sites), channel=np.array(channels))
    assert result['Y'].shape==(97,4,336)
    assert (abs(result['Y'])+result['E']).max()<FS
    if path is not None: np.savez_compressed(path,**result)
    return result

if __name__ == '__main__':
    atlas=build(HERE/'atlas.npz')
    print('peak bound (ticks)',(abs(atlas['Y'])+atlas['E']).max())
    print('component process radii min/max (ticks)',atlas['E'].min(),atlas['E'].max())
    print('max Rii+Rqq incl. tau and delta',float(Q(int(atlas['S'].max()),DROP)*TAU[1]/(1-ETA)))

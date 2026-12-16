"""Choose one extra boundary probe. Certify its optimality using exact rationals.
Python + NumPy + SymPy. The candidate search is heuristic. The upper and lower bounds use fractions.
"""
from mesh_scan import grid, probes, lap, F, DomainMatrix, combinations
import sys
import numpy as np

def proposal(n):
    E=grid(n)
    v=np.arange(n*n)
    board=v.reshape(n,n)
    outer=sorted(set(np.r_[board[:,0],board[:,-1],board[0],board[-1]].tolist()))
    L=np.array(lap(n,E)).astype(float)
    G=np.pad(np.linalg.inv(L),((0,1),(0,1)))
    a,b=np.asarray(E).T
    H=G[:,a]-G[:,b]
    den=1-(H[a,np.arange(len(a))]-H[b,np.arange(len(b))])
    def resp(i,j):
        return (H[i]-H[j])**2/den
    idx,jdx=np.triu_indices(len(E),1)
    def diff(x):
        return np.abs(x[idx]-x[jdx])
    old=np.maximum.reduce([diff(resp(*p)) for p in probes(n)])
    keep=np.argsort(old)
    idx=idx[keep]; jdx=jdx[keep]
    old=old[keep]
    def score(t):
        x=resp(*t)
        k=64
        while True:
            value=np.max([old[:k],np.abs(x[idx[:k]]-x[jdx[:k]])],axis=0).min()
            if k>=len(old) or old[k]>=value: return float(value)
            k*=2
    return max(combinations(outer,2),key=score)

def confirm(n,t):
    E=grid(n)
    probes4=probes(n)+[t]
    G,scale=DomainMatrix.from_Matrix(lap(n,E)).inv_den()
    G=G.to_Matrix(); scale=int(scale)
    def at(i,j):
        return 0 if n*n-1 in (i,j) else int(G[i,j])
    def cross(e,t):
        a,b=e;u,v=t
        return at(a,u)+at(b,v)-at(a,v)-at(b,u)
    def entry(e,t):
        return F(cross(e,t)**2,scale*(scale-cross(e,e)))
    S=[[entry(e,t) for t in probes4] for e in E]
    best=None
    for a,b in combinations(S,2):
        d=abs(a[0]-b[0])
        if best is not None and d>=best: continue
        d=max(d,abs(a[1]-b[1]),abs(a[2]-b[2]),abs(a[3]-b[3]))
        if best is None or d<best:best=d
    # Exact upper bound on every extension by one boundary pair. Each test is
    # rejected by one confusable pair of failed edges. No rounding in this step.
    difficult=[]
    for i,j in combinations(range(len(E)),2):
        if all(abs(S[i][k]-S[j][k])<=best for k in range(3)):
            difficult.append((i,j))
    outer=[v for v in range(n*n) if v%n in (0,n-1) or v//n in (0,n-1)]
    from collections import Counter
    counts=Counter()
    for pair in combinations(outer,2):
        for i,j in difficult:
            if abs(entry(E[i],pair)-entry(E[j],pair))<=best:
                counts[(i,j)]+=1
                break
        else:
            raise AssertionError(('strictly better boundary pair',pair))
    print('number of certified boundary choices',sum(counts.values()))
    print('fault pairs (edge IDs) and count of choices they bound',sorted(counts.items()))
    return best

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 20
    t=tuple(map(int,sys.argv[2:4])) if len(sys.argv)>3 else proposal(n)
    print('side, extra terminal IDs',n,t,flush=True)
    g=confirm(n,t)
    print('exact minimum gap',g)
    print('half gap in ohms',float(g/2))

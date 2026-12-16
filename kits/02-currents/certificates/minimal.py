"""Exact local 2-drive identifiability in the scaled point limit, K=1,2,3.
All reductions are in the prime field. The radicals are built from independent
prime generators. The input is rational and the voltage scale is 2*pi.
"""
from math import isqrt,prod
from itertools import product
from random import Random

def factors(n):
    assert n>0
    for q in range(2,isqrt(n)+1):
        while n%q==0:
            n//=q
            yield q
    if n>1:
        yield n

def field(squares):
    base=sorted(set(r for s in squares for r in factors(s)))
    for p in range(103,5000000,4):
        if all(pow(t,(p-1)//2,p)==1 for t in base) and all(p%d for d in range(2,isqrt(p)+1)):
            roots={t:pow(t,(p+1)//4,p) for t in base}
            assert all(v*v%p==t for t,v in roots.items())
            return p,roots
    raise ValueError('no prime found')

def model(K):
    centers=[[ (0,0,1) ],[ (1,1,1), (2,2,1) ],[(1,1,1),(3,1,1),(2,2,1)]][K-1]
    sites=list(product(range(K+2),range(3 if K==1 else 4)))[:5*K+4]
    if K==1:
        sites=[(x-1,y-1) for x,y in sites]
    sites=[(x,y,0) for x,y in sites]
    return sites,centers

def square(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))

def currents(n,seed):
    rng=Random(seed)
    arms=[[rng.randint(-4,4) for i in range(n-1)] for t in range(2)]
    return [tuple([-sum(v)]+v) for v in arms]

def calculate(K,seed=126):
    sites,centers=model(K)
    n=len(sites)
    p,roots=field({square(x,y) for x in sites for y in sites+centers if x!=y})
    def r(x,y):
        return prod(roots[q] for q in factors(square(x,y)))%p
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))%p
    def jets(a,x):
        u=[b-c for b,c in zip(a,x)]
        inv=pow(r(a,x),-1,p)
        grad=[k*inv**3%p for k in u]
        hess=[[(3*u[i]*u[j]*inv**5-(i==j)*inv**3)%p for j in range(3)] for i in range(3)]
        return grad,hess
    def coeffs(i,j):
        res=[int(i==j==l) for l in range(n)]
        # Changing the diagonal of any body column only adds self columns.
        if i==j:
            return res+[0]*(1+5*K)
        a,b=sites[i],sites[j]
        res+=[pow(r(a,b),-1,p)]
        for x in centers:
            u,H=jets(a,x)
            v,B=jets(b,x)
            res+=[2*dot(u,v)%p]
            res+=[2*(dot(H[k],v)+dot(B[k],u))%p for k in range(3)]
            res+=[sum(dot(s,t) for s,t in zip(H,B))*pow(3,-1,p)%p]
        return res
    co=[[coeffs(i,j) for j in range(n)] for i in range(n)]
    I=currents(n,seed)
    dim=n+1+5*K
    labels=[(i,t) for i in range(1,n) for t in range(2)]
    assert len(labels)==dim+1
    rows=[[sum(I[t][j]*(co[i][j][l]-co[0][j][l]) for j in range(n))%p
           for l in range(dim)] for i,t in labels]
    det=1
    for i in range(dim):
        pivot=next((j for j in range(i,len(rows)) if rows[j][i]),None)
        if pivot is None:
            raise ValueError(('zero pivot',i))
        rows[i],rows[pivot]=rows[pivot],rows[i]
        labels[i],labels[pivot]=labels[pivot],labels[i]
        det=det*rows[i][i]%p
        for j in range(i+1,len(rows)):
            q=rows[j][i]*pow(rows[i][i],-1,p)%p
            rows[j]=[(a-q*b)%p for a,b in zip(rows[j],rows[i])]
    print('K',K,'M',n,'rank',dim,'prime',p,'det',det)
    print('sites',sites,'centers',centers,'roots',roots)
    print('currents',I)
    print('minor in row order (pad,drive), zero-based',labels[:dim])
    assert det!=0
if __name__=='__main__':
    for k in range(1,4):
        calculate(k)

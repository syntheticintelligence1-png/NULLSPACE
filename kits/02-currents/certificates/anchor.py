"""Exact finite-field certificate for the 6-site grounded voltage Jacobian.
Uses only standard Python. Coordinates and applied currents are integers.
The radicands are products of rational primes with independent square classes.
Each square root is built multiplicatively to preserve every field relation.
"""
from math import isqrt,prod

sites=[(0,0),(1,0),(2,0),(5,4),(3,4),(-3,-3)]
patterns=[[1,0,1,0],[0,1,0,2],[0,0,3,-4],[0,0,-1,-1],[0,0,-4,-4]]
currents=[[-sum(row[t] for row in patterns) for t in range(4)]]+patterns

def factors(n):
    for d in range(2,isqrt(n)+1):
        while n%d==0:
            yield d
            n//=d
    if n>1:
        yield n
def norm2(i,j):
    return sum((x-y)**2 for x,y in zip(sites[i],sites[j]))
generators=sorted(set(t for i in range(6) for j in range(i) for t in factors(norm2(i,j))))
def certificate_prime():
    for p in range(103,1000000,4):
        if all(p%d for d in range(2,isqrt(p)+1)) and all(pow(t,(p-1)//2,p)==1 for t in generators):
            return p
    raise ValueError("no prime")
p=certificate_prime()
roots={t:pow(t,(p+1)//4,p) for t in generators}
assert all(v*v%p==t for t,v in roots.items())
print("prime",p,"square roots",roots)
def dist(i,j):
    return prod(roots[t] for t in factors(norm2(i,j)))%p
def deriv(i,j,l):
    if l<6:
        return int(i==j==l)
    if i==j:
        return 0
    k,t=divmod(l-6,2)
    return -(sites[i][t]-sites[j][t])*(int(i==k+2)-int(j==k+2))*pow(dist(i,j),-3,p)%p
def row(i,t):
    return [sum((deriv(i,j,l)-deriv(0,j,l))*currents[j][t] for j in range(6))%p for l in range(14)]
labels=[(i,t) for i in range(1,6) for t in range(4)]
R=[row(i,t) for i,t in labels]
det=1
for l in range(14):
    k=next(i for i in range(l,20) if R[i][l])
    R[l],R[k]=R[k],R[l]
    labels[l],labels[k]=labels[k],labels[l]
    det=det*R[l][l]%p
    for i in range(l+1,20):
        r=R[i][l]*pow(R[l][l],-1,p)%p
        R[i]=[(u-r*v)%p for u,v in zip(R[i],R[l])]
print("chosen rows in order, (pad, drive) both zero-based:",labels[:14])
print("determinant in this order modulo",p,"=",det)
assert det%p

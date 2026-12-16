"""Exact aperture checks on nine disks, with two or three balanced drives."""
from minimal import factors, field, currents, square
from math import prod
from itertools import product
def verify(n=9,k=2,seed=126):
    sites=list(product(range(3 if n==9 else 5), range(3)))[:n]
    sites=[(x-(1 if n==9 else 2),y-1) for x,y in sites]
    p,roots=field({square(a,b) for a in sites for b in sites if a!=b})
    def row(i,j):
        X=sites[i]
        Y=sites[j]
        selfcols=[int(i==j==l) for l in range(n)]
        if i==j:return selfcols+[0]*(6 if k==2 else 12)
        r=prod(roots[t] for t in factors(square(X,Y)))
        a,b=[sum(x*x for x in v) for v in [X,Y]]
        t=sum(x*y for x,y in zip(X,Y))
        quartic=[9*a*b-6*t*(a+b),33*a*b-30*t*(a+b)+6*t*t]
        if k==2:
            jets=[t]+[t*(x+y)-x*b-y*a for x,y in zip(X,Y)]
        else:
            jets=[X[0]*Y[0], X[0]*Y[1]+X[1]*Y[0], X[1]*Y[1]]
            jets+=[X[u]*Y[v]*Y[w]+Y[u]*X[v]*X[w] for u in [0,1] for v,w in [(0,0),(0,1),(1,1)]]
        return selfcols+[pow(r,-1,p)]+jets+quartic
    arr=[[row(i,j) for j in range(n)] for i in range(n)]
    I=currents(n,seed)
    if k==3:I.append(currents(n,seed+1)[0])
    pairs=[(i,t) for i in range(1,n) for t in range(k)]
    m=n+(6 if k==2 else 12)
    A=[[sum(I[t][j]*(arr[i][j][k]-arr[0][j][k]) for j in range(n))%p
        for k in range(m)] for i,t in pairs]
    d=1
    for i in range(m):
        j=next((l for l in range(i,len(A)) if A[l][i]),None)
        if j is None:raise ValueError(('rank deficient',n,i))
        A[i],A[j]=A[j],A[i]
        pairs[i],pairs[j]=pairs[j],pairs[i]
        d=d*A[i][i]%p
        for l in range(i+1,len(A)):
            z=A[l][i]*pow(A[i][i],-1,p)%p
            A[l]=[(a-z*b)%p for a,b in zip(A[l],A[i])]
    print('M',n,'rank',m,'prime',p,'minor',d,'roots',roots)
    print('sites',sites,'currents',I)
    print('row order',pairs[:m])
    assert d
if __name__=='__main__':
    for k in [2,3]:verify(k=k)

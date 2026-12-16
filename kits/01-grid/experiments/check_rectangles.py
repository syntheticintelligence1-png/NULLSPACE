"""Exact checks for the theorem on ordinary pair probes. Requires SymPy."""
from itertools import product
from random import Random
from sympy import zeros, Rational
from sympy.polys.matrices import DomainMatrix

rng = Random(161803)
def reflected(k, unit):
    front=[1 if unit else rng.randrange(1,11) for j in range((k+1)//2)]
    return [front[min(i,k-1-i)] for i in range(k)]
def check(n,m,unit):
    u,v,p,q=[reflected(k,unit) for k in (n-1,m,m-1,n)]
    A,B,C,D,E=0,n-1,n*m-1,n*(m-1),n*(m-1)+1
    L=zeros(n*m)
    edges=[]
    for y,x in product(range(m),range(n)):
        a=n*y+x
        if x<n-1:
            edges.append((a,a+1,Rational(u[x],v[y]), 0, x, y))
        if y<m-1:
            edges.append((a,a+n,Rational(p[y],q[x]), 1, x, y))
    for a,b,c,*_ in edges:
        L[a,a]+=c
        L[b,b]+=c
        L[a,b]-=c
        L[b,a]-=c
    drive=zeros(n*m,5)
    for k,(a,b) in enumerate([(A,B),(D,C),(A,D),(C,B),(A,E)]):
        drive[a,k]=1
        drive[b,k]=-1
    f=(L[:-1,:-1].inv(method="DM")*drive[:-1,:]).col_join(zeros(1,5))
    corners=set()
    adaptive=set()
    horizontal=[]
    vertical=[]
    for a,b,c,o,x,y in edges:
        X,Y,H,J,Z=[abs(f[a,k]-f[b,k]) for k in range(5)]
        mid_h=(o==0 and 2*y==m-1)
        mid_v=(o==1 and 2*x==n-1)
        assert (H==0)==mid_h
        assert (X==Y==0)==mid_v
        if o==0:
            assert abs(X-Y)==H+J and X+Y>H+J
        else:
            assert abs(H-J)==X+Y and H+J>X+Y
        scale=X+Y+H
        last=Z if (H==0 or X==Y==0) else J
        tag=tuple(z/scale for z in (X,Y,H,last))
        assert tag not in adaptive
        adaptive.add(tag)
        if mid_h:
            horizontal.append(Z/X)
        elif mid_v:
            vertical.append(Z/H)
        else:
            assert tag not in corners
            corners.add(tag)
    assert all(x>y>0 for x,y in zip(horizontal,horizontal[1:]))
    assert all(0<x<y for x,y in zip(vertical,vertical[1:]))
    return len(edges)
if __name__=="__main__":
    count=0
    cases=0
    for n,m,unit in product(range(3,10),range(3,10),(True,False)):
        count+=check(n,m,unit)
        cases+=1
    print(f"PASS: {cases} exact rectangle instances, {count} edge rays.")

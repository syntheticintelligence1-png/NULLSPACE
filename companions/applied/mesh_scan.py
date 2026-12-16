"""Exact bench experiment. Python 3.11+, SymPy 1.14. No circuit simulator.
Usage: python mesh_scan.py 3 16 > scan.csv
       python mesh_scan.py --export 3 > witnesses.txt
Vertices are row-major starting at 0. Each edge has unit conductance.
"""
import sys
from math import lcm
from fractions import Fraction as F
from itertools import combinations
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

def grid(n):
    assert n >= 2
    return [(i,i+d) for i in range(n*n) for d in (1,n)
            if (i%n != n-1 if d==1 else i+d<n*n)]

def probes(n):
    bl=n*n-n
    return [(0,n-1),(bl,n*n-1),(0,bl+1)]

def lap(n,edges):
    L=Matrix.zeros(n*n)
    for a,b in edges:
        L[a,a]+=1
        L[b,b]+=1
        L[a,b]-=1
        L[b,a]-=1
    return L[:-1,:-1] # ground the last vertex

def scan(n):
    edges=grid(n)
    G,scale=DomainMatrix.from_Matrix(lap(n,edges)).inv_den()
    G=G.to_Matrix()
    scale=int(scale)
    def at(i,j):
        return 0 if n*n-1 in (i,j) else int(G[i,j])
    def cross(e,t):
        a,b=e
        u,v=t
        return at(a,u)+at(b,v)-at(a,v)-at(b,u)
    # Sherman-Morrison for the grounded Laplacian after deleting e.
    # Retain the change only. The no-fault reading cancels between cases.
    def read(t):
        return [F(cross(e,t)**2,scale*(scale-cross(e,e))) for e in edges]
    signatures=list(zip(*(read(t) for t in probes(n))))
    assert len(set(signatures))==len(edges), ('indistinguishable faults',n)
    closest=None
    for i,j in combinations(range(len(edges)),2):
        a,b=signatures[i],signatures[j]
        gap=abs(a[0]-b[0])
        if closest and gap>=closest[0]:continue
        gap=max(gap,abs(a[1]-b[1]),abs(a[2]-b[2]))
        if not closest or gap<closest[0]:closest=gap,i,j
    gap,i,j=closest
    # A control experiment replacing the offset terminal by the bottom left.
    control=list(zip(*(read(t) for t in probes(n)[:2]+[(0,n*n-n)])))
    return [n,len(edges),len(set(signatures)),len(set(control)),gap,format(float(gap)/2,'.9g'),*edges[i],*edges[j]]

def certificates(n):
    # Independent check by solving each damaged network directly.
    test=probes(n)
    rhs=Matrix(n*n-1,len(test),lambda i,j:int(i==test[j][0])-int(i==test[j][1]))
    E=grid(n)
    rows=[]
    for fault in E:
        L=lap(n,[e for e in E if e!=fault])
        V=L.inv()*rhs
        assert L*V==rhs
        rows.append([[F(x) for x in V.col(j)]+[F(0)] for j in range(len(test))])
    k=lcm(*(x.denominator for row in rows for vec in row for x in vec))
    out=[[[int(k*x) for x in vec] for vec in row] for row in rows]
    sig=[[vec[a]-vec[b] for vec,(a,b) in zip(row,test)] for row in out]
    assert len(set(map(tuple,sig)))==len(E)
    gap=min(max(abs(x-y) for x,y in zip(a,b)) for a,b in combinations(sig,2))
    assert F(gap,k)==scan(n)[4]
    return k,out,sig,gap

if __name__=='__main__':
    if sys.argv[1:2]==['--export']:
        for x in certificates(int(sys.argv[2])): print(x)
    else:
        lo,hi=map(int,sys.argv[1:3] or ['3','15'])
        print('n,edge_count,distinct_offset,distinct_control,min_gap_exact,half_gap_ohms,first_u,first_v,second_u,second_v')
        for n in range(lo,hi+1):print(*scan(n),sep=',',flush=True)

"""Recover every contender's exact minimum. Run in a size directory after search.cpp."""
from fractions import Fraction as F
import numpy as np, json, itertools as it
pairs=[tuple(map(int,line.split())) for line in open('pairs.txt')]
edges=[tuple(map(int,line.split())) for line in open('edges.txt')]
fields=[list(map(int,line.split())) for line in open('fields.txt')]
den=list(map(int,open('den.txt')))
rim=sorted(set(sum(pairs,())))
S=10**16
from math import isqrt
n=isqrt(max(rim)+1)
assert n*n==max(rim)+1
T=np.fromfile('floor.bin',dtype=np.int64).reshape(len(pairs),len(edges))
def exact(p,i):
 s,t=[rim.index(x) for x in pairs[p]]
 return F((fields[i][s]-fields[i][t])**2,den[i])
def rescore(Q):
 d=np.maximum.reduce([np.abs(T[p,:,None]-T[p,None,:]) for p in Q])
 np.fill_diagonal(d,10**18)
 z=int(d.min())
 slack=np.argwhere(np.triu(d<=z+1,1))
 best,i,j=min((max(abs(exact(p,int(i))-exact(p,int(j))) for p in Q),int(i),int(j)) for i,j in slack)
 if abs(best*S-z)>=1: raise ValueError('projection mismatch')
 return best,dict(floor_min=z,pairs=[pairs[p] for p in Q],limiting_edges=[edges[i],edges[j]],gap=str(best),half_gap_microohm=float(best*500000))
out={}
for k in (3,4):
 lines=open('c%d.txt'%k).read().splitlines()
 z=int(lines[0])
 rows=[rescore(list(map(int,line.split()))) for line in lines[1:]]
 best,score=max(rows,key=lambda row:row[0])
 if max(v['floor_min'] for b,v in rows)!=z or best*S<=z-1:raise ValueError('incomplete')
 out['optimal_'+str(k)]=dict(best=score,tied_in_reduced_search=[v for b,v in rows if b==best],filtered_layouts=len(rows))
 proposed=[(0,n-1),(n*n-n,n*n-1),(0,n*n-n+1),(n//3,n*n-1)][:k]
 out['reference_'+str(k)]=rescore([pairs.index(p) for p in proposed])[1]
 out['relative_'+str(k)]=float(best/F(out['reference_'+str(k)]['gap']))
print(json.dumps(out,indent=2))

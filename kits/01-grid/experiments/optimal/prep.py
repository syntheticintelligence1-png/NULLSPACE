"""Generate exact integer data. Only the last projection is rounded down."""
import numpy as np, sys,itertools as it
from pathlib import Path
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix
n=int(sys.argv[1])
d=Path(f'n{n}');d.mkdir(exist_ok=True)
L=Matrix.zeros(n*n)
edges=[(i,j) for i in range(n*n) for j in (i+1,i+n) if j<n*n and (j==i+n or j%n)]
rim=[i for i in range(n*n) if i%n in (0,n-1) or i//n in (0,n-1)]
pairs=list(it.combinations(rim,2))
for i,j in edges:
 L[i,i]+=1;L[j,j]+=1;L[i,j]-=1;L[j,i]-=1
A=L[:-1,:-1]
G,q=DomainMatrix.from_Matrix(A).inv_den()
G=G.to_Matrix()
print('checking inverse', flush=True)
assert q>0 and A*G==Matrix.eye(n*n-1)*q
G=G.tolist()
G=[list(map(int,row))+[0] for row in G];G.append([0]*n**2);q=int(q)
np.savetxt(d/'edges.txt',edges,fmt='%s');np.savetxt(d/'pairs.txt',pairs,fmt='%s')
den=[q*(q-G[i][i]-G[j][j]+G[i][j]+G[j][i]) for i,j in edges];assert min(den)>0
num=[[G[i][s]-G[j][s] for s in rim] for i,j in edges]
np.savetxt(d/'fields.txt',num,fmt='%s');np.savetxt(d/'den.txt',den,fmt='%s')
S=10**16
with open(d/'floor.bin','wb') as out:
 for s,t in it.combinations(range(len(rim)),2):
  np.array([(p[s]-p[t])**2*S//b for p,b in zip(num,den)],dtype=np.int64).tofile(out)
print('done',len(edges),len(pairs))

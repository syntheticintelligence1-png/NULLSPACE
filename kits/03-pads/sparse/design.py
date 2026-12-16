"""Generate proposals only. All validation uses verify.py."""
import itertools
import numpy as np
import sys
import json
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'stack'))
from cuts import dense
from decide import root_rows
A=dict(np.load(ROOT.parent/'stack'/'atlas.npz'))
def restrict(k):
    cols=np.array([14*d+q for d in k for q in range(14)])
    Y=A['Y'][:,:,cols]
    E=A['E'][:,:,cols]
    S=root_rows(Y)+root_rows(E)
    return Y,E,S

def directions(k):
    Y,E,S=restrict(k)
    weights=[]
    for h,j in itertools.combinations(range(97),2):
        weights.append(dense(Y,E,S,h,j))
    W=np.array(weights)
    np.savez_compressed(ROOT/('w%d.npz'%len(k)),W=W,drives=k)
    h,j=np.triu_indices(97,1)
    l2=np.linalg.norm(W,axis=1)[:,None,None]
    v=np.einsum('ij,ilj->il',W,Y[h])
    u=np.einsum('ij,ilj->il',W,Y[j])
    r=np.einsum('ij,ilj->il',abs(W),E[h]+1)[:,:,None]+np.einsum('ij,ilj->il',abs(W),E[j]+1)[:,None,:]
    d=v[:,:,None]-u[:,None,:]
    b=S[h,:,None]+S[j,None,:]
    t=np.maximum(((d-r)/(l2*b)).min(axis=(1,2)),((-d-r)/(l2*b)).min(axis=(1,2)))
    print(k,t.min(),[(h[m],j[m]) for m in t.argsort()[:5]])
    assert t.min()>.001

def exclusions():
    Y=A['Y'].astype(float)[:,::2,:].reshape(194,24,14)
    E=A['E'].astype(float)[:,::2,:].reshape(194,24,14)+1
    h,j=np.triu_indices(194,1)
    h,j=h[h//2!=j//2],j[h//2!=j//2]
    G=(Y*Y).sum(axis=2)
    F=[]
    for d in range(24):
        P=np.maximum(abs(Y[h,d]-Y[j,d])-E[h,d]-E[j,d],0)
        F.append((P*P).sum(axis=1))
    F=np.array(F)
    rows=[]
    for n in range(1,4):
        for k in itertools.combinations(range(24),n):
            s=np.sqrt(G[:,list(k)].sum(axis=1))
            r=np.sqrt(F[list(k)].sum(axis=0))/(s[h]+s[j])
            m=r.argmin()
            p,q=int(h[m])//2,int(j[m])//2
            a=[0]*8
            a[2*(h[m]%2)]=1
            a[4+2*(j[m]%2)]=1
            if n<3 and r[m]>.00099:
                z=dense(*restrict(k),p,q,weights=True)
                a=[]
                for b in [z[:4],z[4:]]:
                    b=np.maximum(b,0)
                    t=np.rint(10**7*b/b.sum()).astype(np.int64)
                    t[t.argmax()]+=10**7-int(t.sum())
                    a.extend(map(int,t))
            rows.append([k,p,q,a])
    (ROOT/'overlap.json').write_text(json.dumps(rows,separators=(',',':')))

if __name__=='__main__':
    n=int(sys.argv[1])
    if n==0: exclusions()
    else: directions({3:[2,14,18],4:[5,7,17,18]}[n])

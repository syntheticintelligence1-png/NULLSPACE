"""Continuum enclosures. Floating proposals, integer RT0 flux & Q1 potentials."""
import os
for e in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[e]='1'
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu
from scipy.sparse.csgraph import breadth_first_order
import itertools,time,json
BASE=Path(__file__).resolve().parent
H=6; F=12; UNIT=F*1000000; VP=100000
MATERIAL=np.array([[400,12,1650,250,700,160],[430,15,1750,300,720,230]])
E=np.eye(20,dtype=np.int64)
D=E[[0,1,2,3,8,9,10,11,12,13]]-E[[4,5,6,7,14,15,16,17,18,19]]
PASS=[np.flatnonzero(row==0) for row in D]
J=np.array([E[t[1:]]-E[t[0]] for t in PASS])
SITES={'cortical':[34,0,40],'deep':[-15,5,5]}
ROWS=[('N','none')]+[(l,s) for s in [*SITES,'other'] for l in 'HI']
def domain():
    axes=np.array([85,100,95])
    pts=np.indices((35,39,37)).reshape(3,-1).T-[17,19,18]
    pts=pts[np.sum(((pts*H)/axes)**2,axis=1)<=1]
    x=pts*H
    N=len(pts)
    lut={tuple(v):i for i,v in enumerate(pts)}
    nbr=np.array([[lut.get(tuple(p+d),-1) for d in np.vstack([-np.eye(3,dtype=int),np.eye(3,dtype=int)])] for p in pts])
    c,a=np.where(nbr[:,3:]>=0); t=nbr[c,a+3]
    d=np.vstack([-np.eye(3),np.eye(3)])
    b,k=np.where(nbr<0); bx=x[b]+d[k]*H/2
    def ring(n,theta,shift):
        th=np.deg2rad(theta); phi=(np.arange(n)+shift)*2*np.pi/n
        return np.c_[np.sin(th)*np.cos(phi),np.sin(th)*np.sin(phi),np.full(n,np.cos(th))]*axes
    targets=np.vstack((ring(8,28,0),ring(12,63,.5)))
    pads=np.array([np.argsort(np.linalg.norm(bx-y,axis=1),kind='stable')[:F] for y in targets])
    assert np.unique(pads).size==F*20 and np.min(bx[pads,2])>0
    v=np.array(list(itertools.product(range(2),repeat=3)))
    vertices,indices=np.unique((pts[:,None]+v).reshape(-1,3),axis=0,return_inverse=True)
    ix=indices.reshape(N,8)
    contracted=np.arange(len(vertices))
    pairs=[]
    for e,ff in enumerate(pads):
        u=set()
        for face in ff:
            axis=k[face]%3
            u.update(ix[b[face],v[:,axis]==int(k[face]>=3)].tolist())
        pairs.append(sorted(u))
    assert sum(map(len,pairs))==len(set(sum(pairs,[])))
    for u in pairs: contracted[u]=u[0]
    uniq,perm=np.unique(contracted,return_inverse=True)
    vid=perm[ix]; ev=np.array([perm[u[0]] for u in pairs])
    assert len(set(ev))==20
    incid=np.zeros((N,20),np.int64)
    for e,w in enumerate(pads): np.add.at(incid[:,e],b[w],1)
    A=sp.coo_matrix((np.ones(len(c)),(c,t)),shape=(N,N)).tocsr()
    order,parent=breadth_first_order(A,int(np.argmin(abs(x).sum(1))),directed=False)
    assert len(order)==N
    lookup={(int(l),int(r)):i for i,(l,r) in enumerate(zip(c,t))}
    tree=[(i,parent[i],lookup[min(i,parent[i]),max(i,parent[i])],1 if i<parent[i] else -1) for i in order[:0:-1]]
    assert np.all(c<t)
    return locals()

def envelopes(G,f,l,s):
    x=G['x']; v=MATERIAL[f]
    p=np.linalg.norm(x/[85,100,95],axis=1)
    dep=np.linalg.norm(x,axis=1)*(1/np.maximum(p,1e-12)-1)
    dep[p==0]=85
    cond=[dep<=9, (dep>=1)&(dep<=17), (dep>=5)&(dep<=19), dep>=6]
    vals=list(v[:4])
    if l!='N':
        if s=='other':
            included=np.zeros(len(x),bool); possible=dep>=6
        else:
            d=np.linalg.norm(x-SITES[s],axis=1)
            included=d<=5
            possible=d<=28
        for a in cond: a[included]=False
        cond.append(possible)
        vals.append(v[4 if l=='H' else 5])
    assert np.all(np.any(cond,axis=0))
    lo=np.where(cond,np.array(vals)[:,None],10**6).min(0)
    hi=np.where(cond,np.array(vals)[:,None],0).max(0)
    return 73*lo,135*hi  # denominator 100000 S/m

def solve(n,i,j,w,b):
    A=sp.coo_matrix((np.r_[w,w,-w,-w],(np.r_[i,j,i,j],np.r_[i,j,j,i])),shape=(n,n)).tocsc()
    lu=splu(A[1:,1:],permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0,options={'SymmetricMode':True})
    return np.vstack([np.zeros((1,19)),lu.solve(b[1:])])

def gram(a):
    a=a.reshape(-1,19)
    if not len(a): return np.zeros((19,19),dtype=object)
    m=int(np.max(np.abs(a)))
    if m*m*len(a)<2**63: return (a.T@a).astype(object)
    assert m*m<2**62
    chunk=(2**62)//(m*m)
    return sum((a[i:i+chunk].T@a[i:i+chunk]).astype(object) for i in range(0,len(a),chunk))

def upper(G,lo):
    c,t,a,N=map(G.get,['c','t','a','N'])
    rhs=G['incid'][:,:19]-G['incid'][:,19,None]
    w=2*(H/1000)/(100000/lo[c]+100000/lo[t])
    pot=solve(N,c,t,w,rhs/F)
    flow=np.rint((pot[t]-pot[c])*w[:,None]*UNIT).astype(np.int64)
    assert abs(flow).max()<UNIT*100
    defect=rhs*(UNIT//F)
    np.add.at(defect,c,flow);np.add.at(defect,t,-flow)
    for i,j,k,sign in G['tree']:
        flow[k]-=sign*defect[i]
        defect[j]+=defect[i]
    q=np.zeros((N,6,19),np.int64)
    q[c,a+3]=q[t,a]=flow
    for e,ff in enumerate(G['pads']):
        q[G['b'][ff],G['k'][ff]]=(np.where(G['k'][ff]<3,-1,1)*(UNIT//F))[:,None]*(E[e,:19]-E[e,19])
    assert np.max(abs(q))<100*UNIT
    assert not np.any(q[:,3:].sum(1)-q[:,:3].sum(1))
    assert np.array_equal(q[c,a+3],q[t,a])
    A=0
    for u in np.unique(lo):
        h=q[lo==u]
        g=gram(h)+gram(h[:,3:]+h[:,:3])
        A=A+g*Q(100000*1000,6*H*int(u)*UNIT**2)
    return A

def lower(G,hi):
    v,vid,ev=G['v'],G['vid'],G['ev']
    edges=np.array([(i,j) for i in range(8) for j in range(i) if np.sum(abs(v[i]-v[j]))==1])
    i,j=[vid[:,q].ravel() for q in edges.T]
    w=np.repeat(hi*H/4e8,12)
    b=np.zeros((vid.max()+1,19))
    b[ev]=E[:,:19]-E[:,19,None]
    p=np.rint(solve(len(b),i,j,w,b)*VP).astype(np.int64)
    assert np.max(np.abs(p))<10**10
    m=(p[ev[:19]]-p[ev[19]]).astype(object)
    A=(m+m.T)*Q(1,VP)
    pc=p[vid]
    for u in np.unique(hi):
        P=pc[hi==u]
        g=0
        for ax in range(3):
            d=(P[:,v[:,ax]==1]-P[:,v[:,ax]==0]).reshape(-1,2,2,19)
            g=g+gram(d)+gram(d.sum(1))+gram(d.sum(2))+gram(d.sum((1,2)))
        A=A-g*Q(H*int(u),36*10**8*VP**2)
    return A

def down(q): return q.numerator//q.denominator
def ceilroot(q):
    assert q>=0
    n=isqrt(down(q))
    return n+int(n*n<q)
def bil(A,x,y):
    return sum(A[i,j]*int(x[i])*int(y[j]) for i in np.flatnonzero(x[:19]) for j in np.flatnonzero(y[:19]))
def bands(U,L):
    delta=U-L
    out=[];r=[]
    for drive,senses in zip(D,J):
        e=bil(delta,drive,drive)
        for q in senses:
            m=bil(U+L,q,drive)*250000
            c=down(m+Q(1,2))
            rad=ceilroot(e*bil(delta,q,q)*250000**2)
            out.append(c);r.append(rad+2)
    return [out,[0]*len(out)], [r,r]

def build():
    assert __debug__
    G=domain()
    print('cells',G['N'],'pad faces',F,flush=True)
    data={k:G[k] for k in ('pts','b','k','pads','vid','ev','v')}
    centers=[];radii=[];mat={}
    cache={}
    for n,(l,s) in enumerate(ROWS):
        cc=[];rr=[]
        for f in range(2):
            start=time.time()
            lo,hi=envelopes(G,f,l,s)
            data[f'lo{n}_{f}']=lo
            data[f'hi{n}_{f}']=hi
            def get(fn,field):
                k=(fn,field.tobytes())
                if k not in cache: cache[k]=fn(G,field)
                return cache[k]
            U,L=get(upper,lo),get(lower,hi)
            assert np.array_equal(U,U.T) and np.array_equal(L,L.T)
            mat[f'{n}_{f}']={k:[[str(q) for q in row] for row in arr] for k,arr in (('U',U),('L',L))}
            c,r=bands(U,L)
            cc.append(c);rr.append(r)
            print(l,s,f,'elapsed',round(time.time()-start,2),'median radius mV',np.median(r)*1e-6,flush=True)
        centers.append(np.ravel(cc));radii.append(np.ravel(rr))
    np.savez_compressed(BASE/'grid.npz',**data)
    (BASE/'grams.json').write_text(json.dumps(mat)+'\n')
    np.savez_compressed(BASE/'atlas.npz',centers=centers,radii=radii,rows=ROWS)
if __name__=='__main__':build()

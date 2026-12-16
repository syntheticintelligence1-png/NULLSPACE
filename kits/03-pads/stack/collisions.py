"""Exact counterexamples for the fixed 336-channel experiment.
Proposal optimization is optional. Soundness follows from rational checks alone.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt,log10
import json
import sys
import numpy as np
from sympy import Matrix
from decide import HERE, Cuts

def geometry():
    links=[]
    for i in range(64):
        for k in [1,4]:
            if i//k%4!=3: links.append((i,i+k,(1,4,8,64)[i//16]))
    links+=[(i,i+16,(20,18,16)[i//16]) for i in range(48)]
    G=np.array([g for i,j,g in links],dtype=np.int64)
    B=np.zeros((len(G),64),dtype=np.int64)
    for l,(i,j,_) in enumerate(links): B[l,i]=1;B[l,j]=-1
    pairs=[(i,j) for i in range(16) for j in range(i+1,16)
            if abs(i%4-j%4)+abs(i//4-j//4)==1]
    U=[];V=[]
    for i,j in pairs:
        I=np.zeros(63,dtype=np.int64)
        I[i]=1;I[j]=-1
        U.append(I)
        for p in range(16):
            if p in (i,j): continue
            r=np.zeros(63,dtype=np.int64)
            r[:16]=-1;r[i]=r[j]=0;r[p]+=14
            V.append(r)
    return G,B[:,:-1],np.array(U),np.array(V)

G,B,U,V=geometry()
UNIT=10**6
PPB=10**9

def propose(h,j):
    from scipy.optimize import minimize
    scans=U.repeat(14,axis=0)
    def model(k,z):
        tau=1.+.01*z[0]
        u=1.+z[1]
        g=G*(1+.001*z[2:])
        e=96+((k-1)%48)
        g[e]*=u
        L=B.T@(g[:,None]*B)
        X=np.linalg.inv(L)
        signal=tau*np.einsum('ij,ij->i',scans@X,V)/14
        F=B@X
        deriv=-tau*(F@scans.T)*(F@V.T)*g[:,None]/14
        grad=np.vstack([.01*signal/tau,deriv[e]/u,deriv*(.001/(1+.001*z[2:]))[:,None]])
        return signal,grad
    def loss(z):
        x,dx=model(h,z[:146]); y,dy=model(j,z[146:])
        d=x-y; num=d@d; den=x@x+y@y
        f=num/den
        df=2*np.r_[dx@(d-f*x),dy@(-d-f*y)]/den
        return 1e5*f,1e5*df
    def band(k):
        return (0.,0.) if k==0 else ((-.95,-.8) if k<=48 else (4.,14.))
    bounds=[q for k in (h,j) for q in [(-1.,1.),band(k)]+[(-1.,1.)]*144]
    z0=np.zeros(292)
    z0[1]=5. if h>48 else band(h)[1]
    z0[147]=band(j)[0] if j>48 else band(j)[1]
    res=minimize(loss,z0,method='L-BFGS-B',jac=True,bounds=bounds,
                 options={'ftol':1e-14,'maxiter':1500,'gtol':1e-9})
    def export(k,z):
        return dict(k=k,tau=int(round(UNIT*(1.+.01*z[0]))),
                    u=int(round(UNIT*(1.+z[1]))),delta=np.rint(1000*z[2:]).astype(int).tolist())
    return [export(h,res.x[:146]),export(j,res.x[146:])]

def exact(world):
    k,t,u,delta=[world[a] for a in ['k','tau','u','delta']]
    assert all(type(x)==int for x in [k,t,u,*delta])
    assert 0<=k<=96 and 750000<=t<=1250000
    assert len(delta)==144 and max(map(abs,delta))<=1000
    assert u==UNIT if k==0 else (50000<=u<=200000 if k<=48 else 5000000<=u<=15000000)
    weights=(UNIT+np.array(delta,dtype=object))*G
    factor=np.full(144,UNIT,dtype=object)
    if k: factor[96+((k-1)%48)]=u
    A=B.T@((weights*factor)[:,None]*B)
    numerator,den=Matrix(A.tolist()).to_DM().inv_den()
    X=np.array([[int(t) for t in row] for row in numerator.to_Matrix().tolist()],dtype=object)
    den=int(den)
    assert den!=0 and np.array_equal(A@X,den*np.eye(63,dtype=object))
    num=np.sum((U@X).repeat(14,axis=0)*V,axis=1)*t*UNIT
    return num,14*den

def certify(pair):
    assert pair[0]['k']!=pair[1]['k']
    a,s=exact(pair[0]); b,t=exact(pair[1])
    # Raw voltages are a/s and b/t. Common midpoint observation.
    p=a*t; q=b*s
    r2=Q(int((p-q)@(p-q)),4*min(int(p@p),int(q@q)))
    limit=isqrt((PPB**2*r2.numerator)//r2.denominator)+1
    assert Q(limit,PPB)**2>r2
    midpoint=np.array([round(Q(int(x)*PPB,2*s*t)) for x in p+q],dtype=np.int64)
    return limit,midpoint

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Checks require normal Python")
    path=HERE/'pairs.json'
    if '--propose' in sys.argv:
        pairs=[propose(54,70),propose(0,38)]
        path.write_text(json.dumps(pairs))
    pairs=json.loads(path.read_text())
    assert [[w['k'] for w in p] for p in pairs]==[[54,70],[0,38]]
    C=Cuts(np.load(HERE/'atlas.npz'),np.load(HERE/'directions.npz')['rms'])
    for pair in pairs:
        limit,y=certify(pair)
        print('hypotheses',[z['k'] for z in pair],'relative radius ppb',limit,
              'SNR at least',-20*log10(limit/PPB),'dB')
        keep=C.rule('rms',40)(y,contract=True)
        assert all(w['k'] in keep for w in pair)
        print('survivors at 40 dB',keep,C.verdict(keep))

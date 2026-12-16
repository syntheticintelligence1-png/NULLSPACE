"""Use a floating solver only to suggest linear witnesses, verify with integers."""
from itertools import combinations
import numpy as np
from scipy.optimize import linprog,minimize
from decide import HERE
import time

def propose(a,b):
    c = np.zeros(9); c[-1] = 1
    eq=np.zeros((2,9)); eq[0,:4]=1; eq[1,4:8]=1
    Y,E = a
    h,j = b
    # Four corners per class. Compute the closest approach of the inflated
    # hulls in max norm, letting the signed gap go negative on overlap.
    Z = np.column_stack([Y[h].T,-Y[j].T])*1.e-6
    n = Z.shape[0]
    A = np.column_stack([np.r_[Z,-Z],-np.ones(2*n)])
    ub = np.tile(E[h]+E[j],2)*1.e-6
    res = linprog(c, A, ub, eq, [1.,1.], bounds=[(0,None)]*8+[(None,None)],
                  method='highs-ds',options={'presolve':False})
    if not res.success:
        res=linprog(c,A,ub,eq,[1.,1.],bounds=[(0,None)]*8+[(None,None)],method="highs-ipm")
    if not res.success: raise ValueError((b,res.message))
    # Orientation unimportant, integer components mandatory.
    w = np.rint(10**6*(res.ineqlin.marginals[n:]-res.ineqlin.marginals[:n])).astype(np.int64)
    if not w.any(): w[np.argmax(abs(Y[h].mean(0)-Y[j].mean(0)))]=1
    return w

def dense(Y,E,S,x,y,weights=False):
    # Minimize the Euclidean distance of zero to the hull of the 16
    # normalized difference boxes. Optimize only to propose a witness.
    V=np.vstack([Y[x],-Y[y]])*1e-8
    D=(np.vstack([E[x],E[y]])+1)*1e-8
    U=np.r_[S[x],S[y]]*1e-8
    A=np.stack([U,np.r_[np.ones(4),-np.ones(4)]])
    b=np.array([1.,0.])
    z0=np.ones(8)/U.sum()
    def residual(z):
        d=z@V
        return np.sign(d)*np.maximum(abs(d)-z@D,0)
    def loss(z):
        r=residual(z)
        return (.5*r@r)*1e3,(V@r-D@abs(r))*1e3
    constraints=dict(type='eq',fun=lambda z:A@z-b,jac=lambda z:A)
    res=minimize(loss,z0,jac=True,constraints=constraints,method='SLSQP',
                 bounds=[(0,None)]*8,options={'ftol':1e-14,'maxiter':150})
    if weights: return res.x
    r=residual(res.x)
    if not np.isfinite(r).all() or np.linalg.norm(r,1)<1e-20: raise ValueError('bad proposal')
    return np.rint(10**7*r/np.linalg.norm(r,1)).astype(np.int64)

def propose_all(atlas,path=HERE/'directions.npz'):
    Y,E=atlas['Y'],atlas['E']
    S=np.linalg.norm(Y,axis=2)+np.linalg.norm(E,axis=2)
    a=Y,E.max(axis=1)
    t=time.perf_counter()
    sparse=[];rms=[]
    for b in combinations(range(len(Y)),2):
        sparse.append(propose(a,b))
        rms.append(dense(Y,E,S,*b))
        if len(sparse)%1000==0:
            print(len(sparse),'pairs proposed',round(time.perf_counter()-t,2),'s',flush=True)
    np.savez_compressed(path,peak=np.array(sparse),rms=np.array(rms))

if __name__=='__main__':
    propose_all(np.load(HERE/'atlas.npz'))

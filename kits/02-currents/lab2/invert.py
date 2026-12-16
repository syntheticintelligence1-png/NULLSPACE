"""Two disjoint preassigned current patterns with full voltage recording."""
from model import Halfspace
from scipy.optimize import least_squares
import numpy as np
from time import perf_counter


def experiment(layout_seed=449,drive_seed=3502):
    # Two interlaced groups in one local boundary patch.
    raw=np.array([(i,j) for i in range(5) for j in range(4)])
    sites=.285*(raw-[2,1.5])
    sites=sites+np.random.default_rng(layout_seed).uniform(-.016,.016,sites.shape)
    rng=np.random.default_rng(drive_seed)
    D=np.zeros_like(sites)
    parity=raw.sum(1)%2
    for s in [0,1]:
        ids=np.flatnonzero(parity==s)
        v=np.r_[np.ones(len(ids)//2),-np.ones(len(ids)//2)]
        rng.shuffle(v)
        D[ids,s]=v/len(ids)
    assert np.max(abs(D.sum(0)))<1e-14 and np.max(abs(D[:,0]*D[:,1]))==0
    return sites,D


def disjoint(Z,D):
    # Keep only undriven pads and center independently to fix gauges.
    out=[]
    for d,v in zip(D.T,Z.T):
        a=v[d==0]
        out.append(a-a.mean())
    return np.concatenate(out)


def observed(model,D,p):
    return model.W@model.forward(p)@(model.W.T@D)


def initial(model,D,Y):
    # Estimate b from disjoint transfer channels in a homogeneous uniform-flux model.
    idx=model.const
    V=model.G[np.ix_(idx,idx)]@D
    if not np.any(D==0):
        # Generic two-current layout, no off-current pads.
        P=np.eye(len(D))-1/len(D)
        contacts=(P[:,:,None]*D[None,:,:]).transpose(0,2,1).reshape(Y.size,-1)
        design=np.column_stack(((P@V).ravel(),contacts/model.area))
        fitted=np.linalg.lstsq(design,Y.ravel(),rcond=None)[0]
        return np.clip(fitted[0],.61,1.69),np.clip(fitted[1:],.002,.85)
    y=disjoint(Y,D)
    v=disjoint(V,D)
    b=np.clip((v@y)/(v@v),.61,1.69)
    diff=Y-b*V
    zi=np.zeros(len(D))
    for d,q in zip(D.T,diff.T):
        active=d!=0
        zi[active]=(q[active]-q[~active].mean())*model.area/d[active]
    return b,np.clip(zi,.002,.85)


def jac_data(model,D,p):
    Z,J=model.forward(p,True)
    WD=model.W.T@D
    raw=model.W@Z@WD
    deriv=(model.W@(J@WD)).reshape(len(p),-1).T
    return raw,deriv


class Residual:
    def __init__(self,model,D,Y):
        self.model=model
        self.D=D
        self.Y=Y
        self.p=None
        self.calls=0
    def evaluate(self,p):
        if self.p is None or not np.array_equal(p,self.p):
            self.p=p.copy()
            self.calls+=1
            V,J=jac_data(self.model,self.D,p)
            self.err=(V-self.Y).ravel()*1.e3
            self.grad=J*1.e3
    def fun(self,p):
        self.evaluate(p)
        return self.err
    def jac(self,p):
        self.evaluate(p)
        return self.grad


def fit(model,D,Y,sign=0,limit=80,show=False):
    N=model.M
    b,z=initial(model,D,Y)
    lower=np.r_[-.28,-.28,.303,.125,.11,.60,np.full(N,.0003)]
    upper=np.r_[.28,.28,.555,.258,5.0,1.70,np.full(N,.89)]
    obj=Residual(model,D,Y)
    fits=[]
    for k in ([.42,2.5] if sign==0 else ([.42] if sign<0 else [2.5])):
        p0=np.r_[0.,0.,.40,.19,k,b,z]
        lo=lower.copy();hi=upper.copy()
        if k>1: lo[4]=1.08
        else: hi[4]=.92
        res=least_squares(obj.fun,p0,jac=obj.jac,bounds=(lo,hi),
                          x_scale='jac',max_nfev=limit,
                          gtol=2.e-9,xtol=1.e-10,ftol=1.e-10)
        fits.append(res)
    best=min(fits,key=lambda x:x.cost)
    if show:
        print('start b %.4f contacts'%(b,),z.min(),z.max())
        for r in fits:
            print('fit',r.x[:6],'norm',np.linalg.norm(r.fun)/1.e3,
                  'status',r.status,r.nfev)
    return best, fits


def sample_params(D,seed=121):
    rng=np.random.default_rng(seed)
    p1=np.r_[.072,-.114,.402,.216,.37,1.04]
    p2=np.r_[-.104,.108,.352,.179,2.8,.88]
    p3=np.r_[.145,.115,.465,.154,1.67,1.15]
    for p in (p1,p2,p3):
        z=np.geomspace(.005,.5,len(D))
        rng.shuffle(z)
        yield np.r_[p,z]


if __name__=='__main__':
    sites,D=experiment()
    eps=.070
    print(D.reshape(5,4,2))
    truth=Halfspace(10,13,8,28,eps,sites,azshift=.55)
    for p in sample_params(D):
        print('truth',p[:6])
        Y=observed(truth,D,p)
        for order,L,nr,nt in [(0,7,4,16),(4,7,5,16)]:
            mod=Halfspace(order,L,nr,nt,eps,sites)
            Y0,J=jac_data(mod,D,p)
            U=np.linalg.qr(J[:,6:])[0]
            Jproj=J[:,:6]-U@(U.T@J[:,:6])
            print('order',order,'Jacobian sigmas',np.linalg.svd(Jproj,compute_uv=False),
                  'disjoint err',max(abs(disjoint(Y0-Y,D))))
            t=perf_counter()
            r,fits=fit(mod,D,Y,show=True)
            print('seconds',perf_counter()-t)

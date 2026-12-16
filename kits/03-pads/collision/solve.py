"""Analytic electrode Jacobian for real positive contact resistance."""
from models import h,np
from scipy.linalg import cho_factor,cho_solve,helmert

def response(ct,S,z,current):
    _,area,mean,patch=ct
    A=S.copy()
    for j,(idx,M) in enumerate(patch):
        A[idx]+=M/z[j]
    X=np.zeros_like(mean)
    # Solve all adjoints with a single Cholesky factorization.
    C=cho_factor(A[:-1,:-1],lower=True,check_finite=False,overwrite_a=True)
    X[:-1]=cho_solve(C,mean[:-1],check_finite=False)
    u=X@current
    v=mean.T@u+(z/area)*current
    J=np.diag(current/area)
    for j,(idx,M) in enumerate(patch):
        p=idx[0].ravel()
        J[:,j]+=X[p].T@(M@u[p])/z[j]**2
    return v-v.mean(),J-J.mean(axis=0)

B=helmert(20)
def symmetric(ct,SH,SI,current,z0=.005,cap=4.,verbose=False):
    # Solve in a fixed-dimensional chart using min-infinity-norm Newton steps.
    x=np.zeros(20)
    for it in range(15):
        z=z0*np.exp(np.array([x,-x])/2)
        H,JH=response(ct,SH,z[0],current)
        I,JI=response(ct,SI,z[1],current)
        v=np.stack([H,I])
        r=B@(H-I)
        A=B@(JH*z[0]+JI*z[1])/2
        if verbose: print(it,max(abs(x)),np.linalg.norm(r))
        if np.linalg.norm(r)<2e-15: break
        # Least Euclidean norm and one vector of the Jacobian nullspace.
        U,s,W=np.linalg.svd(A,full_matrices=True)
        dx=-(W[:-1].T@((U.T@r)/s))
        g=W[-1]
        # Pick the free scalar that minimizes the largest absolute log ratio
        # of the proposed next iterate. The feasibility interval is monotone.
        y=x+dx
        a=0.
        b=np.max(abs(y))+1e-12
        for _ in range(44):
            m=(a+b)/2
            t=np.sort(np.stack([(-m-y)/g,(m-y)/g]),axis=0)
            if t[0].max()<=t[1].min(): b=m
            else: a=m
        t=np.sort(np.stack([(-b-y)/g,(b-y)/g]),axis=0)
        dx+=g*(t[0].max()+t[1].min())*.5
        x+=dx*min(1.,.9/max(1e-15,max(abs(dx))))
        if max(abs(x))>cap: break
    return z,v,it,np.linalg.svd(A,compute_uv=False)[-1]

def bounded(ct,SH,SI,current,z0=.005):
    from scipy.optimize import minimize
    x0=np.zeros(40)
    base=np.broadcast_to(z0,40 if np.isscalar(z0) else (2,20)).ravel()
    def z(x): return (base*np.exp(x)).reshape(2,20)
    cache={}
    def compute(x):
        key=x.tobytes()
        if key not in cache:
            a,b=z(x)
            H,JH=response(ct,SH,a,current)
            I,JI=response(ct,SI,b,current)
            r=B@(H-I)
            A=B@np.column_stack([JH*a,-JI*b])
            cache[key]=(r*1e4,A*1e4,np.stack([H,I]))
        return cache[key]
    bounds=np.log(np.stack([.0005001/base,.4999/base],axis=1))
    u=minimize(lambda x:(x@x,2*x),x0,jac=True,method='SLSQP',bounds=bounds,
               constraints=dict(type='eq',fun=lambda x:compute(x)[0],jac=lambda x:compute(x)[1]),
               options=dict(maxiter=150,ftol=1e-10))
    x=u.x.copy()
    for j in range(8):
        r,A,v=compute(x)
        if np.linalg.norm(r)<2e-11: break
        free=(x>bounds[:,0]+.001)&(x<bounds[:,1]-.001)
        dx=np.linalg.lstsq(A[:,free],-r,rcond=None)[0]
        x[free]+=dx
        x=np.clip(x,*bounds.T)
    r,A,v=compute(x)
    return z(x),v,u.nit+j,np.linalg.svd(A*1e-4,compute_uv=False)[-1]

"""Independent finite-volume scattering for acoustic phasors, SI, exp(+i omega t).
No dependency on inverse code, numerical tables or any other local module.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[var]='1'
import numpy as np
from scipy.fft import dctn,idctn
from scipy.sparse.linalg import LinearOperator,gmres
from dataclasses import dataclass
from functools import lru_cache

@dataclass(frozen=True)
class Medium:
    name: str
    dz: float  # thickness [m]
    rho: float # density [kg/m^3]
    c: float   # speed [m/s]
    loss: float
    def refine(self,h):
        return max(1,int(np.rint(self.dz/16e-6)))*h
    def coefficients(self,h,f):
        zstep=self.dz/self.refine(h)
        a=(self.loss+1j)*2*np.pi*f
        return zstep,a*self.rho,a/(self.rho*self.c**2)

Z0=1.5e6 # reference at each aperture
W=0.010

def cos(x):
    return dctn(x,type=2,norm='ortho',axes=(-2,-1))

def icos(x):
    return idctn(x,type=2,norm='ortho',axes=(-2,-1))

@lru_cache(maxsize=8)
def eigenvalues(n):
    v=(2*n*np.sin(np.pi*np.arange(n)/(2*n))/W)**2
    return v[:,None]+v[None,:]

def connect(A,B):
    """Eliminate pressure on the common face by normal velocity balance."""
    a,b,c=A
    d,e,f=B
    t=1/(c+d)
    return a-b*b*t,-b*e*t,f-e*e*t

def slab(m,n,h,f):
    step,mass,comp=m.coefficients(h,f)
    # normal half-cell inertance and pressure-node shunt, with Z0*v as flow
    z=.5*mass*step/Z0
    y=step*(comp+eigenvalues(n)/mass)*Z0
    b=-1/(z*(2+z*y))
    a=-b*(1+z*y)
    Q=a,b,a
    # Schur doubling of FV cells. No continuum propagator or mode truncation.
    k=m.refine(h)
    result=None
    while k:
        if k%2:result=Q if result is None else connect(result,Q)
        k//=2
        if k:Q=connect(Q,Q)
    return result

def subdomain(stack,n,h,f):
    Q=slab(stack[0],n,h,f)
    for m in stack[1:]:Q=connect(Q,slab(m,n,h,f))
    return Q

def problem(stack,n,h,f,*,interface=None):
    """Prepare one frequency. If interface=j, split before stack[j]."""
    if interface is not None:
        assert 0<interface<len(stack)
    first=subdomain(stack[:interface],n,h,f)
    second=None if interface is None else subdomain(stack[interface:],n,h,f)
    cells=n*n*sum(m.refine(h) for m in stack)
    return first,second,cells

def patterned(A,B,u,v,release):
    """Pressure release on selected interface pixels, perfect bonding on the rest.
    Satisfy the interface equations by a Lagrange multiplier on release pixels.
    """
    a,b,c=A
    d,e,f=B
    H=c-b*b/(a+1)+d-e*e/(f+1)
    rhs=-2*(b*u/(a+1)+e*v/(f+1))
    x=rhs/H
    nit=0
    if release.all():
        x=np.zeros_like(x)
    elif release.any():
        k=int(release.sum())
        def solve(z):
            F=np.zeros_like(x)
            F[release]=z
            return cos(F)/H
        def matvec(z):
            return icos(solve(z))[release]
        def cb(_):
            nonlocal nit
            nit+=1
        op=LinearOperator((k,k),matvec=matvec,dtype=np.complex128)
        lmb,flag=gmres(op,-icos(x)[release],rtol=1e-11,atol=1e-14,
                       restart=100,maxiter=16,callback=cb,callback_type='pr_norm')
        assert flag==0,(flag,nit)
        x+=solve(lmb)
    err=max(np.abs(icos(H*x-rhs)[~release]).max(initial=0),
            np.abs(icos(x)[release]).max(initial=0))
    assert err<5e-8,(err,nit)
    return 2*u/(a+1)-b*x/(a+1),2*v/(f+1)-e*x/(f+1),nit,err

def scatter(P,left,right,release=None):
    """Incident and scattered pressure arrays on both ports."""
    A,B,cells=P
    u=cos(left)
    v=cos(right)
    if B is None:
        assert release is None
        a,b,c=A
        q=2/((1+a)*(1+c)-b*b)
        p=q*((1+c)*u-b*v)
        r=q*((1+a)*v-b*u)
        nit=0
        err=max(abs((a+1)*p+b*r-2*u).max(),abs((c+1)*r+b*p-2*v).max())/len(u)
    else:
        p,r,nit,err=patterned(A,B,u,v,release)
    s,t=icos(p-u),icos(r-v)
    incident=np.sum(abs(left)**2+abs(right)**2)
    outgoing=np.sum(abs(s)**2+abs(t)**2)
    assert outgoing<=incident*(1+1e-8)
    return s,t,dict(cells=cells,iterations=nit,error=err,power=float(outgoing/incident))

def observe(x,w):
    """Conjugated spatial projection. Receiver weights specified by caller."""
    return np.mean(x*w.conj())


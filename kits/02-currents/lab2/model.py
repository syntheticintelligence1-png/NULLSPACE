"""Galerkin complete electrodes on a conducting half-space with one finite sphere.

The first B*M moments are disk-by-disk Zernike coefficients, integrated
against area-normalized disk modes. Use dimensionless lengths. All physics
is linear in applied currents, nonlinear in geometry and conductivities.
See README.md for equations, normalization and limitations.
"""
import os
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key] = '1'
from math import sqrt,factorial,pi
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_jacobi
from scipy.spatial.distance import cdist, pdist
from scipy.linalg import helmert, cho_factor, cho_solve, solve


def layout():
    """An asymmetric 12-disk patch with minimum center spacing above 0.30."""
    return np.array([[-.57,-.44],[-.18,-.39],[.20,-.45],[.57,-.38],
                     [-.53,-.06],[-.14,.03],[.17,-.07],[.51,.06],
                     [-.58,.42],[-.20,.37],[.21,.45],[.57,.42]])


def disk_basis(order,nr,nt,azshift):
    """Normalized Zernikes on the unit disk with probability measure dA/pi."""
    assert nr>=order//2+1 and nt>2*order
    s,w=leggauss(nr)
    s,w=(1+s)/2,w/2
    phi=2*pi*(np.arange(nt)+azshift)/nt
    s=np.repeat(s,nt)
    phi=np.tile(phi,nr)
    w=np.repeat(w/nt,nt)
    xy=np.stack((np.sqrt(s)*np.cos(phi),np.sqrt(s)*np.sin(phi)),axis=1)
    basis=[]; labels=[]
    for n in range(order+1):
        for m in range(n%2,n+1,2):
            R=s**(m/2)*eval_jacobi((n-m)//2,0,m,2*s-1)
            R=R*sqrt((n+1)*(2 if m else 1))
            for t in range(2 if m else 1):
                basis.append(R*(np.sin(m*phi) if t else np.cos(m*phi)))
                labels.append((n,m,t))
    F=np.array(basis)
    X=F*w
    assert np.max(abs(X@F.T-np.eye(len(labels)))) < 2e-12
    return xy,X,labels


def homogeneous(centers,eps,xy,X,labels):
    """Half-space Neumann interaction blocks. Same-disk integrals are exact."""
    M=len(centers); B=len(labels)
    G=np.zeros((M,B,M,B))
    for i,(n,m,t) in enumerate(labels):
        for j,(l,k,u) in enumerate(labels):
            if (m,t)!=(k,u): continue
            den=pi**2*eps*(1-(n-l)**2)*(n+l+1)*(n+l+3)
            G[np.arange(M),i,np.arange(M),j]=8*sqrt((n+1)*(l+1))/den
    for i in range(M):
        for j in range(i):
            K=(1/(2*pi))/cdist(xy[i],xy[j])
            G[i,:,j,:]=X@K@X.T
            G[j,:,i,:]=G[i,:,j,:].T
    return G.reshape(M*B,M*B)


def pole_labels(L):
    # order m, phase (cosine or sine), degree l. Drop the zero mode.
    return [(m,t,l) for m in range(L+1) for t in range(2 if m else 1)
            for l in range(max(m,1),L+1)]


def pole_translation(labels):
    """Mirror-sphere reflection coefficients without powers of radius/depth."""
    T=np.zeros((len(labels),len(labels)))
    for i,(m,t,j) in enumerate(labels):
        for k,(u,v,l) in enumerate(labels):
            if (m,t)!=(u,v): continue
            den=factorial(j+m)*factorial(j-m)*factorial(l+m)*factorial(l-m)
            T[i,k]=(-1)**(j+l)*factorial(j+l)/sqrt(den)
    return T


def harmonics(dx,dy,dz,R,L):
    """Cartesian irregular real harmonics with the addition-theorem normalization.

    Return values sqrt(R) * R^l / r^(l+1) times angular mode Y_lm.
    Supports complex-step derivatives of positions and radius if desired.
    """
    d2=dx*dx+dy*dy+dz*dz
    f=R/d2
    tx,ty,tz=dx*f,dy*f,dz*f
    t2=R*f
    c=np.sqrt(f)
    s=0*c
    rows=[]
    for m in range(L+1):
        if m:
            c,s=-(2*m-1)*(tx*c-ty*s),-(2*m-1)*(ty*c+tx*s)
        for a in ([c,s] if m else [c]):
            back,cur=0,a
            for l in range(m,L+1):
                if l:
                    norm=sqrt((2 if m else 1)*factorial(l-m)/factorial(l+m))
                    rows.append(cur*norm)
                if l<L:
                    cur,back=((2*l+1)*tz*cur-(l+m)*t2*back)/(l+1-m),cur
    return np.stack(rows)


class Halfspace:
    """Physical parameters p=(x,y,d,R,kappa,b,z_1,...,z_M).

    b=1/sigma0. Sphere conductivity is kappa*sigma0. Centers are
    (x,y,d) with d>R>0. Area-specific contact impedances z_i>0.
    """
    def __init__(self,order=4,L=7,nr=5,nt=16,eps=.085,centers=None,azshift=.2):
        self.centers=layout() if centers is None else np.array(centers)
        assert pdist(self.centers).min()>2*eps>0
        self.M=len(self.centers)
        self.eps=eps
        self.area=pi*eps**2
        xy,self.X,self.labels=disk_basis(order,nr,nt,azshift)
        xy=self.centers[:,None,:]+eps*xy[None,:,:]
        self.nodes=xy
        self.G=homogeneous(self.centers,eps,xy,self.X,self.labels)
        self.L=L
        self.poles=pole_labels(L)
        self.deg=np.array([e[-1] for e in self.poles])
        self.tpow=self.deg[:,None]+self.deg[None,:]+1
        self.trans=pole_translation(self.poles)
        self.B=len(self.labels)
        self.const=np.arange(self.M)*self.B
        self.hidden=np.flatnonzero(np.arange(len(self.G))%self.B!=0)
        self.W=helmert(self.M).T  # balanced orthonormal columns

    def sample(self,geometry):
        x,y,d,R=geometry
        dx=self.nodes[:,:,0]-x
        dy=self.nodes[:,:,1]-y
        vals=harmonics(dx.ravel(),dy.ravel(),-d,R,self.L)
        return (vals.reshape(len(self.poles)*self.M,-1)@self.X.T).reshape(len(self.poles),-1)

    def scattering(self,d,R,kappa):
        beta=self.deg*(1-kappa)/(self.deg*(1+kappa)+1)
        T=self.trans*(R/(2*d))**self.tpow
        # A = (I-beta T)^(-1) beta. This also works when kappa=1.
        base=np.eye(len(T))-beta[:,None]*T
        inv=solve(base,np.eye(len(base)),check_finite=False)
        A=inv*beta[None,:]
        return (A+A.T)/2,T,inv

    def forward(self,p,jac=False,return_flux=False):
        M,B,W=self.M,self.B,self.W
        x,y,d,R,kappa,b=p[:6]
        assert d>R>0 and b>0 and kappa>0 and len(p)==M+6 and min(p[6:])>0
        V=self.sample(p[:4])
        A,T,inv=self.scattering(d,R,kappa)
        raw=b*(self.G+(V.T@A@V)/pi)
        raw.flat[::len(raw)+1]+=np.repeat(p[6:]/self.area,B)
        # Constrained flux minimizer for each balanced drive.
        L=np.zeros((len(raw),M-1))
        L[self.const,:]=W
        H=self.hidden
        if len(H):
            factor=cho_factor(raw[np.ix_(H,H)],lower=True,check_finite=False)
            L[H,:]=cho_solve(factor,-raw[np.ix_(H,self.const)]@W,check_finite=False)
        Z=W.T@raw[self.const,:]@L
        Z=(Z+Z.T)/2
        if return_flux: return Z,L
        if not jac: return Z
        # dZ = L^T d(raw) L by stationarity. No differentiating a Cholesky factor.
        C=V@L
        D=A@C
        dZ=np.empty((len(p),M-1,M-1))
        AT=(T*self.tpow)@D
        for i in range(3):
            # Centered differences only for the sampled basis factor V.
            h=2.e-6
            shift=np.zeros(4)
            shift[i]=h
            vdot=(self.sample(p[:4]+shift)-self.sample(p[:4]-shift))/(2*h)
            P=(vdot@L).T@D
            dZ[i]=b/pi*(P+P.T-(D.T@AT)/d if i==2 else P+P.T)
        P=((self.deg+.5)[:,None]*C).T@D
        dZ[3]=b/pi*(P+P.T+D.T@AT)/R
        bp=-self.deg*(2*self.deg+1)/(self.deg*(1+kappa)+1)**2
        E=inv.T@C
        dZ[4]=b/pi*(E.T@(bp[:,None]*E))
        dZ[5]=L.T@self.G@L+(C.T@D)/pi
        F=L.reshape(M,B,M-1)
        dZ[6:]=F.transpose(0,2,1)@F/self.area
        return Z,dZ

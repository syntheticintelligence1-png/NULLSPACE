"""Two disjoint, interacting finite conducting spheres and their Neumann images.

The half-space is z>0. Each sphere has 3 location coordinates, radius
and conductivity ratio. The last parameters are background resistivity and
all independent disk contacts. Orthogonal projection translates each sphere's
scattering into the other's regular field. The multiple-scattering system is
solved at the chosen multipole order, not truncated at one scattering event.
"""
from invert import *
from model import harmonics,leggauss,pi,solve,cho_factor,cho_solve


class Pair(Halfspace):
    def __init__(self,*args,nquad=None,**kwargs):
        super().__init__(*args,**kwargs)
        nr=nquad or self.L+6
        nt=2*nr+1
        u,w=leggauss(nr)
        u=np.repeat(u,nt)
        w=np.repeat(.5*w/nt,nt)
        phi=np.tile(np.arange(nt)*(2*pi/nt),nr)
        a=np.sqrt(1-u*u)
        self.omega=np.array([a*np.cos(phi),a*np.sin(phi),u])
        sph=harmonics(*self.omega,1.,self.L)
        self.project=(2*self.deg[:,None]+1)*sph*w[None,:]
        self.parity=np.array([(-1.)**(l+m) for m,t,l in self.poles])
        assert abs(self.project@sph.T-np.eye(len(sph))).max()<4.e-12

    def translation(self,delta,r,s,mirror=False):
        pts=delta[:,None]+r*self.omega
        U=harmonics(*pts,s,self.L)
        if mirror:
            U*=self.parity[:,None]
        return np.sqrt(r)*(self.project@U.T)

    def cross(self,u,v):
        delta=u[:3]-v[:3]
        T=self.translation(delta,u[3],v[3])
        delta[2]+=2*v[2]
        T+=self.translation(delta,u[3],v[3],True)
        return T

    def forward(self,p,jac=False,return_flux=False):
        g1,g2,b=p[:5],p[5:10],p[10]
        assert len(p)==self.M+11 and min(p[10:])>0
        assert all(g[2]>g[3]>0 and g[4]>0 for g in (g1,g2))
        assert np.linalg.norm(g1[:3]-g2[:3])>g1[3]+g2[3]
        geom=(g1,g2)
        n=len(self.deg)
        diag=[self.trans*(g[3]/(2*g[2]))**self.tpow for g in geom]
        W=self.W
        V=np.vstack([self.sample(g[:4]) for g in geom])
        T12=self.cross(g1,g2)
        T=np.block([[diag[0],T12],[T12.T,diag[1]]])
        betas=[self.deg*(1-g[4])/(self.deg*(1+g[4])+1) for g in geom]
        beta=np.concatenate(betas)
        inv=solve(np.eye(len(T))-beta[:,None]*T,np.eye(len(T)),check_finite=False)
        A=inv*beta[None,:]
        A=(A+A.T)/2
        raw=b*(self.G+V.T@A@V/pi)
        raw.flat[::len(raw)+1]+=np.repeat(p[11:]/self.area,self.B)
        F=np.zeros((len(raw),self.M-1))
        F[self.const,:]=W
        H=self.hidden
        if len(H):
            fac=cho_factor(raw[np.ix_(H,H)],lower=True,check_finite=False)
            F[H,:]=cho_solve(fac,-raw[np.ix_(H,self.const)]@W,check_finite=False)
        Z=W.T@raw[self.const,:]@F
        Z=(Z+Z.T)/2
        if return_flux: return Z,F
        if not jac: return Z
        dZ=np.empty((len(p),self.M-1,self.M-1))
        C=V@F
        D=A@C
        E=inv.T@C
        h=2.e-6
        # Relative x and y differentiate both direct and mirrored cross fields.
        # Vertical derivatives use difference and sum respectively.
        delta=g1[:3]-g2[:3]
        dt=[]
        for mirror in (False,True):
            sep=delta.copy()
            if mirror: sep[2]+=2*g2[2]
            for j in range(3):
                w=np.eye(3)[j]*h
                plus=self.translation(sep+w,g1[3],g2[3],mirror)
                minus=self.translation(sep-w,g1[3],g2[3],mirror)
                dt.append((plus-minus)/(2*h))
        for i,g in enumerate(geom):
            I=slice(i*n,(i+1)*n)
            for j in range(3):
                w=np.eye(4)[j]*h
                dV=(self.sample(g[:4]+w)-self.sample(g[:4]-w))/(2*h)
                d12=(-1)**i*dt[j]+(1 if j==2 else (-1)**i)*dt[j+3]
                P=(dV@F).T@D[I]+D[:n].T@d12@D[n:]
                block=P+P.T
                if j==2:
                    block-=D[I].T@(diag[i]*self.tpow)@D[I]/g[2]
                dZ[5*i+j]=b/pi*block
            # Every V and T row has a factor R^(l+1/2). The same
            # radius also occurs on the matching column of T.
            P=(((self.deg+.5)[:,None])*(C[I]+(T@D)[I])).T@D[I]
            dZ[5*i+3]=b/(pi*g[3])*(P+P.T)
            bp=-self.deg*(2*self.deg+1)/(self.deg*(1+g[4])+1)**2
            dZ[5*i+4]=b/pi*(E[I].T@(bp[:,None]*E[I]))
        dZ[10]=F.T@self.G@F+(C.T@D)/pi
        F=F.reshape(self.M,self.B,self.M-1)
        dZ[11:]=F.transpose(0,2,1)@F/self.area
        return Z,dZ


def pair_fit(model,D,Y,starts=((.42,.42),(.42,2.5),(2.5,.42),(2.5,2.5)),
             limit=65,refine=None,show=False):
    b,z=initial(model,D,Y)
    lower=np.r_[-.36,-.19,.232,.095,.11, .19,-.19,.232,.095,.11,.6,np.full(len(D),.0003)]
    upper=np.r_[-.19,.19,.44,.178,5., .36,.19,.44,.178,5.,1.7,np.full(len(D),.89)]
    if refine is not None: starts=[refine[[4,9]]]
    obj=Residual(model,D,Y)
    fits=[]
    for k1,k2 in starts:
        p0=np.r_[-.257,0.,.315,.144,k1, .257,0.,.315,.144,k2,b,z] if refine is None else refine
        lo=lower.copy(); hi=upper.copy()
        for i in [4,9]:
            if p0[i]>1: lo[i]=1.08
            else: hi[i]=.92
        res=least_squares(obj.fun,p0,jac=obj.jac,bounds=(lo,hi),x_scale='jac',
                          max_nfev=limit,gtol=1.e-9,xtol=1.e-10,ftol=1.e-10)
        if show:
            print('trial',res.x[:11],np.linalg.norm(res.fun)*.001,res.status,res.nfev,flush=True)
        fits.append(res)
    return min(fits,key=lambda r:r.cost),fits


def test_parameters(M):
    z=np.geomspace(.005,.5,M)
    np.random.default_rng(5513).shuffle(z)
    return np.r_[-.245,.054,.310,.157,.38, .252,-.065,.281,.151,2.31, .96,z]


if __name__=='__main__':
    sites,D=experiment()
    p=test_parameters(len(D))
    t=perf_counter()
    fine=Pair(10,12,9,30,.07,sites,azshift=.55)
    Y=observed(fine,D,p)
    print('truth',p[:11],perf_counter()-t)
    for n,L,nr,nt in [(4,7,5,16),(6,9,6,20)]:
        t=perf_counter()
        h=Pair(n,L,nr,nt,.07,sites)
        for g in (p[:5],p[5:10]):
            exact=h.trans*(g[3]/(2*g[2]))**h.tpow
            projected=h.translation(np.array([0.,0.,2*g[2]]),g[3],g[3],True)
            print('mirror residual',np.max(abs(exact-projected)))
        print('transpose residual',np.max(abs(h.cross(p[:5],p[5:10])-h.cross(p[5:10],p[:5]).T)))
        Yor,J=jac_data(h,D,p)
        print('cost',perf_counter()-t,'error',max(abs(disjoint(Yor-Y,D))))
        for i in range(11):
            q=np.eye(len(p))[i]*1.e-5
            y1=observed(h,D,p+q)
            y2=observed(h,D,p-q)
            print(i,np.max(abs((y1-y2).ravel()/(2.e-5)-J[:,i])))
        U=np.linalg.qr(J[:,11:])[0]
        Jproj=J[:,:11]-U@(U.T@J[:,:11])
        print('sv',np.linalg.svd(Jproj,compute_uv=False))
        t=perf_counter()
        if n==4: r,_=pair_fit(h,D,Y,show=True)
        else: r,_=pair_fit(h,D,Y,refine=r.x,show=True)
        print('best',r.x[:11], 'elapsed',perf_counter()-t)

"""Four passive disks. One fixed body, helper-voltage matching only."""
from oracle import *
from scipy.optimize import root


def layout():
    sites=np.array([(i,j) for i in range(8) for j in range(6)],float)
    sites=.235*(sites-[3.5,2.5])+np.random.default_rng(64429).uniform(-.014,.014,sites.shape)
    passive=np.array([20,26,21,27])  # SW, SE, NW, NE of the central cell.
    active=np.array([i for i in range(len(sites)) if i not in passive])
    return sites,passive,active


def point_gradients(mod,p,passive):
    # Derivatives in the observation variable only. Omit singular self terms.
    x,y,d,R,k,b=p
    centers=mod.centers[passive]
    offset=centers[:,None,:]-centers[None,:,:]
    length=np.linalg.norm(offset,axis=-1)
    np.fill_diagonal(length,np.inf)
    grad=-offset/(2*pi*length[:,:,None]**3)
    V=harmonics(centers[:,0]-x,centers[:,1]-y,-d,R,mod.L)
    SV=mod.scattering(d,R,k)[0]@V
    for axis in range(2):
        delta=1.e-20j*np.eye(2)[axis]
        U=harmonics(centers[:,0]-x+delta[0],centers[:,1]-y+delta[1],-d,R,mod.L)
        grad[:,:,axis]+=(U.imag.T@SV)/(pi*1.e-20)
    grad*=b
    W=grad[:,0]-grad[:,1]
    U=np.array([grad[:,2]-grad[:,0],grad[:,3]-grad[:,0]])
    target=np.column_stack([-W[:2,1],W[:2,0]])
    matrix=np.einsum('ijk,jk->ij',U[:,:2],target)
    return target,matrix


def taylor_rows(mod,p,passive,active):
    # Fourier coefficients on a complex circle give directional Taylor
    # coefficients of the analytic continuation of the uniform-source field.
    x,y,d,R,k,b=p
    nodes=mod.nodes[active]
    source=mod.sample(p[:4])[:,mod.const[active]]
    Sv=mod.scattering(d,R,k)[0]@source
    dirs=np.array([[1.,0.],[0.,1.],[.6,.8],[.6,-.8]])
    wave=np.exp(2j*pi*np.arange(40)/40)
    powers=np.arange(1,4)[:,None]
    radius=.064
    C=(radius*wave[None,:])**(-powers)/len(wave)
    rows=[]
    for j in passive:
        pts=(mod.centers[j]+radius*dirs[:,None,:]*wave[None,:,None]).reshape(-1,2)
        V=harmonics(pts[:,0]-x,pts[:,1]-y,-d,R,mod.L)
        dx=pts[:,None,None,0]-nodes[None,:,:,0]
        dy=pts[:,None,None,1]-nodes[None,:,:,1]
        base=(1./np.sqrt(dx*dx+dy*dy))@mod.X[0]
        field=b*(base/2+V.T@Sv)/pi
        Taylor=C@field.reshape(len(dirs),len(wave),-1)
        assert abs(Taylor.imag).max()<1.e-9
        rows.append(Taylor.real.transpose(1,0,2))
    return rows


def select_drive(mod,p,G,passive,active,mode):
    target,mat=point_gradients(mod,p,passive)
    A=[np.ones(len(active))]
    vals=[0.]
    fourth=radial_fourth(mod,p,passive[:2],active)
    if mode=='point':
        T=taylor_rows(mod,p,passive,active)
        for j in range(2):
            A.extend([T[j][0,0],T[j][0,1],T[j][1,0]+T[j][1,1],fourth[j]])
            vals.extend([*target[j],0.,0.])
        for j in (2,3):
            for deg in range(1,4):
                A.extend(T[j][deg-1,:deg+1])
                vals.extend([0.]*(deg+1))
    else:
        # 2 xi and 2 eta are the two linear Zernike modes. The linear
        # projection of a local gradient is h/2 times that gradient.
        modes=[i for i,(n,m,t) in enumerate(mod.labels) if 1<=n<=3]
        low=[mod.labels.index((n,m,t)) for n,m,t in [(1,1,0),(1,1,1),(2,0,0)]]
        for j in range(2):
            A.extend(G[np.ix_(mod.B*passive[j]+np.array(low),mod.const[active])])
            A.append(fourth[j])
            vals.extend([*(target[j]*mod.eps/2),0.,0.])
        for j in (2,3):
            A.extend(G[np.ix_(mod.B*passive[j]+np.array(modes),mod.const[active])])
            vals.extend([0.]*9)
    A=np.array(A)
    scale=np.linalg.norm(A,axis=1)
    A/=scale[:,None]
    vals=np.array(vals)/scale
    assert A.shape==(27,44) and np.linalg.matrix_rank(A)==27
    v=np.linalg.lstsq(A,vals,rcond=None)[0]
    assert np.max(abs(A@v-vals))<1.e-10
    I=np.zeros(mod.M);I[active]=v/abs(v).sum()
    return I,1/abs(v).sum(),np.linalg.cond(A),np.linalg.cond(mat)


def stable_terms(mod,p,passive,active,I,gamma):
    # Exact constraints are inserted into the Taylor expansion of the
    # uniform-source incident field. Only its radial and linear coefficients
    # are recomputed. No contact term or hidden-mode correction is removed.
    from math import comb,factorial
    x,y,d,R,k,b=p
    c=mod.centers[passive]
    Sv=mod.scattering(d,R,k)[0]@(mod.sample(p[:4])[:,mod.const[active]]@I[active])
    J=10
    labels={m:i for i,m in enumerate(pole_labels(mod.L+2*J))}
    def terms(obs):
        offset=obs[:,None,None,:]-mod.nodes[active][None,:,:,:]
        r2=(offset*offset).sum(axis=3)
        V=harmonics(obs[:,0]-x,obs[:,1]-y,-d,R,mod.L+2*J)
        out=[]
        for j in range(1,J+1):
            free=(comb(2*j,j)**2/16**j)*(r2**(-j-.5)@mod.X[0])@I[active]
            modes=[]
            for m,t,l in mod.poles:
                q=factorial(l+2*j+m)*factorial(l+2*j-m)/(factorial(l+m)*factorial(l-m))
                modes.append(V[labels[m,t,l+2*j]]*np.sqrt(q))
            ball=np.array(modes).T@Sv*((-1)**j/(4**j*factorial(j)**2*R**(2*j)))
            out.append(b*(free/2+ball)/pi*mod.eps**(2*j))
        return np.array(out)
    powers=terms(c)
    powers[0]=0.
    powers[1,:2]=0.
    unit=(mod.nodes[0]-mod.centers[0])/mod.eps
    radius2=np.sum(unit**2,axis=1)
    radial=np.array([i for i,(n,m,t) in enumerate(mod.labels) if n and m==0])
    radial_values=powers.T@np.array([mod.X[radial]@radius2**j for j in range(1,J+1)])
    linear=np.array([mod.labels.index((1,1,t)) for t in range(2)])
    target,_=point_gradients(mod,p,passive)
    linear_values=np.zeros((4,2))
    linear_values[:2]=gamma*target*mod.eps/2
    for axis in range(2):
        deriv=terms(c+1.e-20j*np.eye(2)[axis]).imag/1.e-20
        deriv[0,2:]=0.
        factor=np.array([1/((j+1)*(j+2)) for j in range(1,J+1)])
        linear_values[:,axis]+=mod.eps*(factor@deriv)
    idx=mod.B*passive[:,None]+np.r_[radial,linear]
    return idx,np.column_stack([radial_values,linear_values])


class Smooth:
    # On separated disks the regular
    # coefficient of degrees n,l has form h^(n+l) times a smooth function
    # of h^2. Reconstruct that function from moderate quadrature radii.
    # Only passive-to-active hidden-mode blocks are replaced below.
    def __init__(self,sites,p,passive,active,radii):
        self.radii=radii
        self.values=[]
        for h in self.radii:
            m=Halfspace(*MID,h,sites,azshift=.2)
            G=basis_kernel(m,p)
            hidden=np.arange(1,m.B)
            self.r=(active[:,None]*m.B+hidden).ravel()
            self.u=(passive[:,None]*m.B+hidden).ravel()
            n=np.tile([lab[0] for lab in m.labels],m.M)
            self.degree=n[self.u,None]+n[None,self.r]
            self.values.append(G[np.ix_(self.u,self.r)]/h**self.degree)
    def evaluate(self,G,h):
        A=G.copy()
        B=0.
        for i,x in enumerate(self.radii):
            others=np.delete(self.radii,i)
            weight=np.prod((h*h-others**2)/(x*x-others**2))
            B=B+weight*self.values[i]
        A[np.ix_(self.u,self.r)]=B*h**self.degree
        A[np.ix_(self.r,self.u)]=A[np.ix_(self.u,self.r)].T
        return A


class Local:
    """Eliminate all active hidden modes once. Keep only the passive blocks."""
    def __init__(self,mod,G,passive,active,z,I,radial=None):
        self.s=mod.area
        self.base=z[passive].copy()
        self.nb=mod.B-1
        hidden=np.arange(1,mod.B)
        r=(active[:,None]*mod.B+hidden).ravel()
        u=(passive[:,None]*mod.B+hidden).ravel()
        weights=np.zeros((mod.M,4))
        weights[:,0]=I
        weights[passive,1:]=np.array([[1.,-1.,-1.],[-1.,0.,0.],[0.,1.,0.],[0.,0.,1.]])
        B=G[np.ix_(r,r)]
        B.flat[::len(r)+1]+=np.repeat(z[active]/self.s,self.nb)
        rhs=G[:,mod.const]@weights
        if radial is not None:rhs[radial[0],0]=radial[1]
        C=G[np.ix_(r,u)]
        fact=cho_factor(B,lower=True,check_finite=False)
        reduced=cho_solve(fact,np.column_stack([C,rhs[r]]),check_finite=False)
        self.S=G[np.ix_(u,u)]-C.T@reduced[:,:len(u)]
        self.R=C.T@reduced[:,len(u):]-rhs[u]
        self.F=self.flux(np.zeros(4))
    def flux(self,t):
        S=self.S.copy()
        S.flat[::len(S)+1]+=np.repeat(self.base*(1+t)/self.s,self.nb)
        return cho_solve(cho_factor(S,lower=True,check_finite=False),self.R,check_finite=False)
    def difference(self,t):
        # Work with relative changes directly to avoid subtracting nearby z.
        H=self.flux(t)
        wt=np.repeat(self.base/self.s,self.nb)
        change=H[:,1:].T@(wt*np.repeat(t,self.nb)*self.F[:,0])
        # Local derivative in relative coordinates via stationary fluxes.
        J=(H[:,1:]*(wt*H[:,0])[:,None]).reshape(4,self.nb,3).sum(axis=1).T
        direct=-self.R[:,1:].T@(H[:,0]-self.F[:,0])
        assert max(abs(change-direct))<1.e-13
        return change,J
    def compare(self):
        unmatched,_=self.difference(np.array([.1,-.1,0.,0.]))
        helper,_=self.difference(np.array([0.,0.,.1,-.1]))
        def f(x):
            v,J=self.difference(np.r_[x,.1,-.1])
            return v[1:],J[1:,:2]
        scale=max(abs(f(np.zeros(2))[1]).ravel())
        def fun(x):
            v,j=f(x)
            return v/scale,j/scale
        result=root(fun,[0.,0.],jac=True,tol=1.e-11)
        assert min(result.x)>-1
        change,J=self.difference(np.r_[result.x,.1,-.1])
        assert abs(change[1:]).max()<max(abs(helper[1:]))*1.e-8
        return np.array([abs(unmatched[0]),abs(change[0]),abs(result.x).max()]),abs(change[1:]).max(),max(abs(helper[1:])),np.linalg.cond(J[1:,:2])


def main():
    sites,passive,active=layout()
    p=np.array([.072,-.114,.402,.216,.37,1.04])
    factors=np.exp(np.random.default_rng(511).uniform(-1.,1.,len(sites)))
    results={}
    ancillary=[]
    smooth=Smooth(sites,p,passive,active,np.linspace(.007,.032,7))
    alt=Smooth(sites,p,passive,active,np.linspace(.009,.036,8))
    checks=[]
    for level in range(13):
        h=.07/2**level
        mod=Halfspace(*MID,h,sites,azshift=.2)
        G=basis_kernel(mod,p)
        I,gamma,k,km=select_drive(mod,p,G,passive,active,'point')
        ancillary.append(['point',h,gamma,min(abs(I[active])),k,km])
        stable=stable_terms(mod,p,passive,active,I,gamma)
        smoothG=smooth.evaluate(G,h) if h<.007 else G
        tests=[('stable',I,smoothG,stable)]
        if level<=10:tests.append(('direct',I,G,None))
        if level<=6:
            Iv,g,kv,_=select_drive(mod,p,G,passive,active,'modes')
            ancillary.append(['modes',h,g,min(abs(Iv[active])),kv,km])
            tests.append(('modes',Iv,G,None))
        for name,scale in [('fixed',.08),('scaled',1.5*h)]:
            for mode,drive,mat,rhs in tests:
                local=Local(mod,mat,passive,active,scale*factors,drive,rhs)
                info=local.compare()
                results.setdefault((mode,name),[]).append((h,*info))
            if level>=4:
                a=results['stable',name][-1][1]
                mat=alt.evaluate(G,h)
                b=Local(mod,mat,passive,active,scale*factors,I,stable).compare()[0]
                checks.append([name,h,*abs(b/a-1)])
    out=['Four passive disks on 48-pad patch, one fixed body and drive per h and constraint recipe.',
         'Unmatched = absolute W change for primary shifts +10%, -10% without helper shifts.',
         'Matched = absolute W change for helper shifts +10%, -10%, primaries adjusted to hold U1,U2.',
         'Comp = largest relative primary adjustment. Slopes ordered as unmatched, matched, comp.',
         'Residual = maximum helper error after matching. Before = before matching. cond = helper Jacobian.',
         'Stable = point constraints with low Taylor coefficients imposed and smooth hidden coupling below .007.',
         'Direct = point constraints with straight quadrature. Modes = Zernike alternative.',
         'Final stable radius is a stress test. Its matched slope is sensitive to floating point error.']
    for key,block in results.items():
        out.extend([' '.join(key),'h            unmatched    matched      comp         slopes                       residual    before      cond'])
        last=None
        for h,y,err,base,cnd in block:
            slope=' '*28 if last is None else ''.join('%9.4f'%v for v in np.log2(last/y))+' '
            out.append('%.12f '%h+''.join('%.5e  '%v for v in y)+slope+'  %.3e   %.3e  %.3g'%(err,base,cnd))
            last=y
    out.extend(['Relative differences under a second interpolation grid for passive-active hidden blocks.',
                'regime  h                 unmatched      matched       comp'])
    out.extend('%-6s  %.12f    %.5e   %.5e     %.5e'%tuple(line) for line in checks)
    out.extend(['Constraint diagnostics','mode  h              gamma       minimum current   row condition   M condition'])
    out.extend('%-5s %.8f    %.5e   %.5e        %.4g      %.4g'%tuple(line) for line in ancillary)
    txt='\n'.join(out)+'\n'
    Path('four.txt').write_text(txt)
    print(txt)


if __name__=='__main__':main()

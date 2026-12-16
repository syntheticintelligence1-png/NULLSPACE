"""Fit a sphere, a background, all contacts and unknown two-dimensional pad offsets.

Two fixed A electrodes anchor the frame. Three patterns use A, one uses B.
All measured voltages are available under each balanced pattern.
"""
from invert import *
from trials import FINE,MID,COARSE,EPS,random_problem
from model import pi, cdist
from pathlib import Path
import csv


def four_design():
    sites,ref=experiment()
    D=np.zeros((len(ref),4))
    A=np.flatnonzero(ref[:,0]!=0)
    rng=np.random.default_rng(9277)
    D[A,:3]=rng.normal(size=(len(A),3))
    D[A,:3]-=D[A,:3].mean(0)
    D[A,:3]/=abs(D[A,:3]).sum(0)
    D[:,3]=ref[:,1]
    pinned=np.array([0,18])
    assert all(k in A for k in pinned)
    moving=np.array([k for k in range(len(D)) if k not in pinned])
    return sites,D,moving


class Mobile(Halfspace):
    def __init__(self,*args,moving=None,**kwargs):
        super().__init__(*args,**kwargs)
        self.sites=self.centers.copy()
        self.original=self.nodes.copy()
        self.moving=moving
        self.ij=[(i,j) for i in range(self.M) for j in range(i)]
        self.nphys=6+self.M
    def refresh(self,offsets):
        # No self block changes on translation of an entire disk.
        shift=np.zeros_like(self.sites)
        shift[self.moving]=offsets.reshape(-1,2)
        nodes=self.original+shift[:,None,:]
        self.nodes=nodes
        K=self.G.reshape(self.M,self.B,self.M,self.B)
        deriv=np.zeros((2,self.M,self.B,self.M,self.B))
        X=self.X
        for i,j in self.ij:
            u,v=nodes[i],nodes[j]
            r2=cdist(u,v,metric='sqeuclidean')
            A=(1/(2*pi))/np.sqrt(r2)
            block=X@A@X.T
            K[i,:,j,:]=block
            K[j,:,i,:]=block.T
            mult=-A/r2
            for k in (0,1):
                d=X@(mult*(u[:,None,k]-v[None,:,k]))@X.T
                deriv[k,i,:,j,:]=d
                deriv[k,j,:,i,:]=-d.T
        self.gprime=deriv
    def forward(self,p,jac=False):
        self.refresh(p[self.nphys:])
        q=p[:self.nphys]
        if not jac: return super().forward(q)
        Z,J=super().forward(q,jac=True)
        _,F=super().forward(q,return_flux=True)
        V=self.sample(p[:4])
        A,*_=self.scattering(*p[2:5])
        D=A@(V@F)
        ext=np.zeros((len(self.moving),2,self.M-1,self.M-1))
        Fs=F.reshape(self.M,self.B,-1)
        for k in (0,1):
            # A pad shift is the negative of a sphere-center shift on just
            # the corresponding node block. The sphere self-image is fixed.
            u=np.eye(4)[k]*2.e-6
            dV=-(self.sample(p[:4]+u)-self.sample(p[:4]-u))/(4.e-6)
            mat=self.gprime[k].reshape(len(F),len(F))@F+dV.T@D/pi
            P=Fs.transpose(0,2,1)@mat.reshape(self.M,self.B,-1)
            ext[:,k]=p[5]*(P+P.transpose(0,2,1))[self.moving]
        return Z,np.concatenate([J,ext.reshape(-1,self.M-1,self.M-1)])


def fit_mobile(mod,D,Y,init=None,limit=70,nominal_center=None):
    sites=mod.centers
    if hasattr(mod,"moving"):mod.refresh(np.zeros(2*len(mod.moving)))
    n=len(sites)
    P=np.eye(n)-1/n
    nominal=mod.G[np.ix_(mod.const,mod.const)]
    V=P@nominal@D
    T=(P[:,:,None]*D[None,:,:]).transpose(0,2,1).reshape(Y.size,n)
    est=np.linalg.lstsq(np.column_stack([V.ravel(),T/mod.area]),Y.ravel(),rcond=None)[0]
    b=np.clip(est[0],.61,1.69)
    z=np.clip(est[1:],.002,.85)
    off=np.zeros(2*len(getattr(mod,"moving",())))
    lower=np.r_[-.28,-.28,.303,.125,.11,.60,np.full(n,.0003),off-.008]
    upper=np.r_[.28,.28,.555,.258,5.0,1.70,np.full(n,.89),off+.008]
    center=[0.,0.,.4]
    if nominal_center is not None:
        center=nominal_center
        lower[:3]=center-.035
        upper[:3]=center+.035
    obj=Residual(mod,D,Y)
    fits=[]
    for k in ([.42,2.5] if init is None else [init[4]]):
        p0=np.r_[center,.19,k,b,z,off] if init is None else init
        lo=lower.copy();hi=upper.copy()
        if k>1: lo[4]=1.08
        else: hi[4]=.92
        res=least_squares(obj.fun,p0,jac=obj.jac,bounds=(lo,hi),
                          x_scale='jac',max_nfev=limit,
                          gtol=2.e-9,xtol=1.e-10,ftol=1.e-10)
        fits.append(res)
    return min(fits,key=lambda x:x.cost),fits


def params(case,moving,displacement):
    p=random_problem(case,20)
    # Same RNG sequence as stress.py but no shifts on the two anchors.
    gen=np.random.default_rng(741100+case)
    gen.choice([-1.,1.],size=20)
    phi=gen.uniform(0.,2*np.pi,size=20)
    shift=np.stack([np.cos(phi),np.sin(phi)],axis=1)*displacement
    return np.r_[p,shift[moving].ravel()]


def simulate(sites,D,moving,p):
    actual=sites.copy(); actual[moving]+=p[26:].reshape(-1,2)
    truth=Halfspace(*FINE,EPS,actual,azshift=.55)
    return observed(truth,D,p[:26])


def diagnostic(model,D,p):
    _,J=jac_data(model,D,p)
    s=np.linalg.svd(J,compute_uv=False)
    U=np.linalg.qr(J[:,6:])[0]
    phys=J[:,:6]-U@(U.T@J[:,:6])
    q=np.linalg.svd(phys,compute_uv=False)
    return dict(rank=np.linalg.matrix_rank(J),s_max=s[0],s_min=s[-1],
                cond=s[0]/s[-1],col_cond=np.linalg.cond(J/np.linalg.norm(J,axis=0)),
                body_max=q[0],body_min=q[-1])


def worker(case):
    sites,D,moving=four_design()
    p=params(case,moving,.001)
    Y=simulate(sites,D,moving,p)
    noise=np.random.default_rng(117636+case).normal(size=Y.shape)
    noise-=noise.mean(0)
    rows=[]
    for mode in ('mobile','nominal'):
        def build(spec):
            if mode=='mobile':
                return Mobile(*spec,EPS,sites,azshift=.2,moving=moving)
            return Halfspace(*spec,EPS,sites,azshift=.2)
        mod=build(COARSE)
        mid=build(MID)
        diag=diagnostic(mid,D,p) if mode=='mobile' else {}
        for sd in [0.,2.e-6]:
            data=Y+noise*sd
            first,branch=fit_mobile(mod,D,data,limit=70)
            final,_=fit_mobile(mid,D,data,init=first.x,limit=30)
            x=final.x
            delta=np.zeros(36) if mode=='nominal' else x[26:]
            center_err=np.linalg.norm(x[:3]-p[:3])/p[3]
            re=abs(x[3]/p[3]-1)
            ke=abs(x[4]/p[4]-1)
            side=int((x[4]-1)*(p[4]-1)>0)
            ok=int(side and center_err<=.1 and re<=.1 and ke<=.2)
            worst=np.max(np.linalg.norm((delta-p[26:]).reshape(-1,2),axis=1))
            row=dict(case=case,model=mode,sd=sd,success=ok,sign=side,
                     center_over_R=center_err,rel_R=re,rel_kappa=ke,max_pad_error=worst,
                     residual=np.linalg.norm(final.fun)/1000,
                     status=final.status,nfev=final.nfev,
                     low_status=branch[0].status,high_status=branch[1].status,**diag)
            fields=['x','y','d','R','kappa','b']+['z%d'%j for j in range(len(D))]
            fields+=['d%s%d'%(axis,j) for j in moving for axis in 'xy']
            for i,name in enumerate(fields):
                row[name]=p[i]
                row[name+'_fit']=np.r_[x[:26],delta][i]
            rows.append(row)
    return rows


def report(data):
    sites,D,moving=four_design()
    p=params(0,moving,.001)
    mod=Mobile(*MID,EPS,sites,moving=moving,azshift=.2)
    y,J=jac_data(mod,D,p)
    du=np.random.default_rng(1258).normal(size=len(p))
    du[:26]=0
    delta=1.e-5
    a=observed(mod,D,p+delta*du)
    b=observed(mod,D,p-delta*du)
    err=(a-b).ravel()/(2*delta)-J@du
    mod0=Mobile(*MID,EPS,sites,moving=np.arange(len(sites)),azshift=.2)
    shifts=np.zeros_like(sites)
    shifts[moving]=p[26:].reshape(-1,2)
    _,J0=jac_data(mod0,D,np.r_[p[:26],shifts.ravel()])
    s0=np.linalg.svd(J0,compute_uv=False)
    txt=['Four drives, 20 disks, two A anchors, 18 unknown pad offsets of size 0.001.',
         'First case MID at truth, randomized displacement-only directional derivative check.',
         'max abs error %.4g, relative L2 %.4g'%(max(abs(err)),np.linalg.norm(err)/np.linalg.norm(J@du)),
         'First case MID at truth with NO anchors, 66 parameters, smallest 6 singular values:',
         ' '.join('%.5g'%x for x in s0[-6:]),
         'MID Jacobian at truth, all parameters in raw units, column-normalized condition also given.',
         'case rank    s_max    s_min       cond   col_cond  body_max  body_min']
    for row in data:
        if row['model']=='mobile' and row['sd']==0:
            txt.append('%4d  %3d'% (row['case'],row['rank'])+
                       ''.join('%11.4g'%row[k] for k in ['s_max','s_min','cond','col_cond','body_max','body_min']))
    txt+=['All cases included. Medians of fractional errors and maximum pad location error.',
          'model     volt_sd   center/R    radius     kappa      maxpad    side  pass  maxit']
    for mode in ['mobile','nominal']:
        for sd in [0.,2.e-6]:
            sub=[r for r in data if r['model']==mode and r['sd']==sd]
            def vals(k):return np.array([r[k] for r in sub])
            txt.append('%-8s %8.1g'%(mode,sd)+
                       ''.join('%11.4g'%np.median(vals(k)) for k in ['center_over_R','rel_R','rel_kappa','max_pad_error'])+
                       '    %d/%d   %d/%d     %d'%(sum(vals('sign')),len(sub),sum(vals('success')),len(sub),sum(vals('status')==0)))
    return '\n'.join(txt)+'\n'


if __name__=='__main__':
    from multiprocessing import Pool
    import os
    data=[]
    with Pool(int(os.getenv('JOBS','3'))) as pool:
        for rows in pool.imap(worker,range(8)):
            data.extend(rows)
            print('Completed case',rows[0]['case'],flush=True)
            with open('mobile.csv','w',newline='') as f:
                out=csv.DictWriter(f,fieldnames=list(data[0]))
                out.writeheader()
                out.writerows(data)
    result=report(data)
    Path('mobile.txt').write_text(result)
    print(result)

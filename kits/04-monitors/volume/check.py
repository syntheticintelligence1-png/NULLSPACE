"""Independent monolithic FV assembly, consistency screens, no inverse code."""
from fv import *
from run import RIN,KS,model,summary
from scipy.sparse import coo_matrix
import json

def direct(s,z,mask,r_in):
    n=s.shape[1]
    S=np.repeat(s,np.array(LENGTHS)*n,axis=0)
    sigma=np.broadcast_to(S[:,None,:],(24*n,n,n))
    N=sigma.size
    u=np.arange(N).reshape(sigma.shape)
    edges=[]
    for ax in range(3):
        a=np.moveaxis(u,ax,0)
        b=np.moveaxis(sigma,ax,0)
        g=2/(n*(1/b[1:]+1/b[:-1]))
        edges.append((a[1:].ravel(),a[:-1].ravel(),g.ravel()))
    assert not np.any(mask)
    for e in range(4):
        h=0 if e<2 else -1
        m=3*n//8
        block=slice(-m,None) if e%2 else slice(0,m)
        cells=u[h,block,:].ravel()
        g=1/(n*n*z[e]+n/(2*sigma[h,block,:].ravel()))
        edges.append((cells,np.full_like(cells,N+e),g))
    if np.isfinite(r_in): edges.append((np.array([N+1]),np.array([N+3]),np.array([1/r_in])))
    i,j,g=[np.concatenate(a) for a in zip(*edges)]
    K=coo_matrix((np.r_[g,g,-g,-g],(np.r_[i,j,i,j],np.r_[i,j,j,i])),shape=(N+4,N+4)).tocsc()
    B=np.zeros((N+4,2),complex)
    B[N:]=TARGET
    v=np.zeros_like(B)
    v[:-1]=spla.splu(K[:-1,:-1],permc_spec='MMD_AT_PLUS_A').solve(B[:-1])
    residual=np.max(abs(K@v-B))
    return TARGET.T@v[N:],float(residual)

def check():
    if not __debug__: raise RuntimeError("Do not disable assertions")
    output=[]
    n=8
    for y in (False,True):
        row=model(3,3,1)
        s=np.repeat((1/row['rho'])[:,None],n,axis=1)
        if y: s[2,:n//2]=.11
        M,*_=mapping(n,s if y else s[:,0],row['z'],row['mask'])
        for r in [np.inf,RIN]:
            actual,res=direct(s,row['z'],row['mask'],r)
            expected=M-np.outer(M[:,1],M[1,:])/(r+M[1,1])
            d=float(np.max(abs(actual-expected)))
            assert d<2e-7 and res<1.e-8
            output.append(dict(test='3D sparse',cells=24*n**3,lateral=y,load=bool(np.isfinite(r)),max_delta=d,residual=res))
    for n in (16,32,64):
        row=model(3,3,3)
        s=1/row['rho']
        A,*_=mapping(n,s,row['z'],row['mask'])
        B,*_=mapping(n,np.repeat(s[:,None],n,axis=1),row['z'],row['mask'])
        d=float(np.max(abs(A-B)))
        assert d<4e-8
        output.append(dict(test='two Schur factorizations',cells=24*n**3,max_delta=d))
    data=dict(np.load(ROOT/'scans.npz'))
    m=data['kind']=='model'
    x=data['Z']
    assert len(m)==3000 and m.sum()==2820
    assert np.all(data['z'].real>0)
    assert np.max(abs(abs(data['z']).max(1)/abs(data['z']).min(1)-1000.))<1.e-9
    assert np.min(np.linalg.eigvalsh(x.real))>0
    assert np.allclose(data['loaded'],x[:,1,0]/(1+x[:,1,1]/RIN))
    assert np.allclose(data['compliance'],x[:,0,0]-x[:,0,1]*data['loaded']/RIN)
    for k in KS:
        for c in range(4):
            group=m&(data['k']==k)&(data['label']==c)
            ref=np.array([1/k,1,4 if c&1 else 1,1,7 if c&2 else 1,1,1/k])
            assert group.sum()==141
            assert np.max(abs(data['rho'][group]/ref-1))<=.05000000001
    z=summary(data)
    assert abs(z['max_reciprocity'])<3e-8
    assert max(x['max_Z_delta'] for x in z['examples'])<2e-6
    print(json.dumps(output,indent=2))
    (ROOT/'independent.json').write_text(json.dumps(output,indent=2)+'\n')
if __name__=='__main__': check()

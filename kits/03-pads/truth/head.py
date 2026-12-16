"""Deformed four-layer head phantoms. All example signals are synthetic."""
import os
for e in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[e]='1'
import csv, argparse, time, json
from pathlib import Path
import numpy as np
from scipy.spatial import ConvexHull, cKDTree
import scipy.sparse as sp
from scipy.sparse.linalg import splu
from scipy.linalg import solve
import meshpy.tet as tet

AXES=np.array([85.,100.,95.]) # mm
CENTERS={'cortical':np.array([34.,0.,40.]), 'deep':np.array([-15.,5.,5.])}
FREQ=np.array([10000,100000])
SIG=np.array([[.40,.012,1.65,.25,.70,.16],[.43,.015,1.75,.30,.72,.23]]) # S/m
DRIVE=np.array([(i,i+4) for i in range(4)]+[(i,i+6) for i in range(8,14)])
I=.0005*(np.eye(20)[DRIVE[:,0]]-np.eye(20)[DRIVE[:,1]])
PASS=np.array([np.flatnonzero(i==0) for i in I])
P=np.eye(20)-.05
norm=lambda x: np.linalg.norm(x,axis=-1)
unit=lambda x: x/norm(x)[...,None]
def directions(n):
    # Frequency n icosahedral geodesic sphere
    base=np.array([[0,a,b*(1+np.sqrt(5))/2] for a in [-1,1] for b in [-1,1]])
    p=unit(np.vstack([np.roll(base,j,axis=1) for j in range(3)]))
    b=np.array([(j,k,n-j-k) for j in range(n+1) for k in range(n-j+1)])/n
    a=(b@p[ConvexHull(p).simplices]).reshape((-1,3))
    u=unit(np.unique(np.round(a,12),axis=0))
    assert len(u)==10*n*n+2
    return u,np.sort(ConvexHull(u).simplices,axis=1)

def shape(body,u):
    # Smooth low-order shape perturbation and nonuniform skull field.
    rng=np.random.default_rng(75903+body)
    Q,_=np.linalg.qr(rng.normal(size=(3,3)))
    x,y,z=(u@Q).T
    h=rng.uniform(-np.pi,np.pi,3)
    dr=1.8*np.sin(3*x+h[0])*np.cos(2*y+h[1])+1.1*np.sin(3*z+h[2])
    skull=6*(1+.2*np.sin(3*x+2*z+h[1])*np.cos(2*y+h[2]))
    r=AXES*u
    return r+dr[:,None]*unit(r),skull,dr

def pads(body):
    def ring(th,n,off):
        ph=2*np.pi*(np.arange(n)+off)/n
        th=np.deg2rad(th)
        return np.stack([np.sin(th)*np.cos(ph),np.sin(th)*np.sin(ph),np.cos(th)*np.ones(n)],axis=1)
    u=np.vstack((ring(28,8,0),ring(63,12,.5)))
    x,_,_=shape(body,u)
    rng=np.random.default_rng(28763+body)
    v=rng.normal(size=u.shape)
    d=unit(v-u*(v*u).sum(axis=1,keepdims=True))*rng.uniform(1,2.5,(len(u),1))
    q,_,_=shape(body,unit(u+d/AXES))
    assert np.min(cKDTree(q).query(q,k=2)[0][:,1])>24
    return q,norm(q-x)

def mesh(body,n,radial):
    u,tri=directions(n)
    surface,skull,dr=shape(body,u)
    steps=np.array([radial,radial,max(radial-1,1)])
    depth=[np.zeros(len(u)),np.full(len(u),5.),5+skull,7+skull]
    ds=[(1-j/m)*depth[k]+(j/m)*depth[k+1] for k,m in enumerate(steps) for j in range(m)]+depth[-1:]
    layers=[surface-unit(surface)*d[:,None] for d in ds]
    info=tet.MeshInfo()
    info.set_points(layers[-1].tolist())
    info.set_facets(tri.tolist())
    m=tet.build(info,options=tet.Options('pq1.35Y'),max_volume=50*(16/n)**3)
    xyz=np.asarray(m.points)
    assert np.allclose(xyz[:len(u)],layers[-1])
    nd=len(u)
    i,j,k=tri.T
    # The global ordering selects the same face diagonal on both sides.
    pris=np.vstack([np.stack(rows,axis=1) for rows in [(i,j,k,k+nd),(i,j,j+nd,k+nd),(i,i+nd,j+nd,k+nd)]])
    cells=np.vstack([pris+j*nd for j in range(len(ds)-1)]+[np.asarray(m.elements)+(len(ds)-1)*nd])
    region=np.r_[np.repeat(np.arange(3),len(pris)*steps),np.full(len(m.elements),3)]
    xyz=np.vstack(layers[:-1]+[xyz])
    V=xyz[cells]
    A=V[:,1:]-V[:,:1]
    vol=np.abs(np.linalg.det(A))/6 # mm^3
    assert np.min(vol)>1e-7
    # Sum volumes must match the polyhedron exactly.
    t=surface[tri]
    assert abs(vol.sum()-np.abs(np.linalg.det(t)).sum()/6)<1.e-5
    G=np.linalg.inv(A)
    G=np.concatenate([-G.sum(axis=2,keepdims=True),G],axis=2)
    unitK=(G.transpose(0,2,1)@G)*(vol[:,None,None]*1e-3) # gradient in mm^-1, scale to m
    stats=dict(body=body,n=n,radial=steps.tolist(),nodes=len(xyz),tets=len(cells),surface_triangles=len(tri),
               skull_mm=[min(skull),max(skull)],deform_mm=[min(dr),max(dr)],
               min_tet_mm3=vol.min(),brain_ml=vol[region==3].sum()/1e3)
    return xyz,tri,cells,region,vol,unitK,stats

def bary(samples):
    # One quadrature node per equal-area subtriangle.
    a=np.array([(j+1/3,k+1/3,samples-j-k-2/3) for j in range(samples) for k in range(samples-j)])
    b=np.array([(j+2/3,k+2/3,samples-j-k-4/3) for j in range(samples) for k in range(samples-j-1)])
    return np.vstack([a,b])/samples

def contacts(xyz,tri,q):
    B=bary(16)
    v=xyz[tri]
    A=norm(np.cross(v[:,1]-v[:,0],v[:,2]-v[:,0]))*5e-7 # m²
    data=[]
    for c in q:
        f=np.flatnonzero(norm(v.mean(1)-c)<12+norm(v-v.mean(1,keepdims=True)).max()+1e-8)
        valid=norm(B@v[f]-c)<=12
        M=(B.T@(valid[:,:,None]*B))*(A[f,None,None]/len(B))
        ok=valid.any(1)
        el=tri[f[ok]]
        ids,loc=np.unique(el.ravel(),return_inverse=True)
        Mat=assemble(len(ids),loc.reshape(-1,3),M[ok]).toarray()
        data.append((ids,Mat))
    ids=np.unique(np.concatenate([s for s,m in data]))
    area=np.array([m.sum() for s,m in data])
    # For Neumann total currents, eliminate electrode potentials analytically.
    # K_bulk + Σ_l z_l^-1(M_l - m_l m_l^T/a_l), RHS Σ_l (m_l/a_l) I_l.
    mean=np.zeros((len(ids),20))
    patch=[]
    for j,(ns,M) in enumerate(data):
        idx=np.searchsorted(ids,ns)
        m=M.sum(1)
        mean[idx,j]=m/area[j]
        patch.append((np.ix_(idx,idx),M-np.outer(m,m)/area[j]))
    return ids,area,mean,patch

def assemble(size,cell,local):
    row=np.broadcast_to(cell[:,:,None],local.shape).ravel()
    col=np.broadcast_to(cell[:,None,:],local.shape).ravel()
    return sp.coo_matrix((local.ravel(),(row,col)),(size,size)).tocsc()

def lesion_data(xyz,cells,region,vol):
    # Uniform 64 equal-volume subtets by 2 levels of red refinement;
    # symmetric 4-point quadrature in each.
    e=np.eye(4)
    a,b,c,d=e
    p,q,r,s,t,u=[(e[i]+e[j])/2 for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]]
    R=np.array([[a,p,q,r],[b,p,s,t],[c,q,s,u],[d,r,t,u],[p,u,q,r],[p,u,r,t],[p,u,t,s],[p,u,s,q]])
    assert np.allclose(abs(np.linalg.det(R)),.125)
    h=1/np.sqrt(5)
    B=((h*e+(1-h)/4)@(R[:,None]@R)).reshape(-1,4)
    out={}
    for loc,c in CENTERS.items():
        V=xyz[cells]
        centroid=V.mean(axis=1)
        rr=np.cbrt(30000*3/(4*np.pi))
        idx=np.flatnonzero(norm(centroid-c)<=rr+norm(V-centroid[:,None]).max(1))
        ds=norm(B@V[idx]-c)
        for size in (10,20,30):
            radius=np.cbrt(size*1000*3/(4*np.pi))
            frac=(ds<=radius).mean(axis=1)
            ok=frac>0
            ids=idx[ok]
            assert (region[ids]==3).all(), 'lesion leaves brain'
            out[loc,size]=(ids,frac[ok],np.dot(vol[ids],frac[ok])/1000)
    return out

def order(A):
    """METIS symmetric ordering for the interior, with pure SciPy fallback."""
    try:
        import ctypes as ct, ctypes.util
        lib=ct.util.find_library('metis')
        if not lib: raise OSError('missing libmetis')
        L=ct.CDLL(lib)
        # METIS 5 uses 40 idx_t entries. Detect the packaged integer width.
        opts=np.full(160,19532,np.int32)
        if L.METIS_SetDefaultOptions(opts.ctypes.data_as(ct.c_void_p))!=1:
            raise OSError("METIS options unavailable")
        written=np.count_nonzero(opts!=19532)
        if written not in (40,80): raise OSError("Unsupported METIS")
        idx=np.int32 if written==40 else np.int64
        metis=L.METIS_NodeND
    except (OSError,AttributeError):
        return sp.csgraph.reverse_cuthill_mckee(A,symmetric_mode=True)
    B=A.tocsr(copy=True)
    B.setdiag(0)
    B.eliminate_zeros()
    B.sort_indices()
    n=B.shape[0]
    arrays=[np.array([n],idx),np.asarray(B.indptr,idx),np.asarray(B.indices,idx),None,None,np.empty(n,idx),np.empty(n,idx)]
    status=metis(*[None if a is None else a.ctypes.data_as(ct.c_void_p) for a in arrays])
    assert status==1
    assert np.array_equal(np.sort(arrays[5]),np.arange(n))
    return arrays[5]

def condense(K,term):
    # Symmetric permutation. A fixed ground at a retained node makes the matrix
    # nonsingular. Its contribution is removed after elimination.
    rest=np.setdiff1d(np.arange(K.shape[0]),term)
    perm=np.r_[rest[order(K[rest][:,rest])],term]
    A=K[perm][:,perm].tocsc()
    A[-1,-1]+=1.
    A.sort_indices()
    lu=splu(A,permc_spec='NATURAL',diag_pivot_thresh=0.,options={'Equil':False,'SymmetricMode':True})
    assert np.array_equal(lu.perm_c,np.arange(len(perm))) and np.array_equal(lu.perm_r,lu.perm_c)
    m=len(term)
    S=lu.L[-m:,-m:].toarray()@lu.U[-m:,-m:].toarray()
    S[-1,-1]-=1.
    sym=np.linalg.norm(S-S.T,np.inf)/np.linalg.norm(S,np.inf)
    zero=np.linalg.norm(S.sum(1),np.inf)/np.linalg.norm(S,np.inf)
    assert max(sym,zero)<1e-10
    return (S+S.T)*.5,sym,zero

def lesion_schurs(data,contacts0,lesions,f):
    xyz,tri,cells,region,vol,unitK,stats=data
    pads=contacts0[0]
    ls=np.unique(np.concatenate([cells[ids].ravel() for ids,_,_ in lesions.values()]))
    term=np.r_[pads,ls]
    sig=SIG[f]
    K=assemble(len(xyz),cells,unitK*sig[region,None,None])
    S,sym,zero=condense(K,term)
    stats.update(lesion_nodes=len(ls),patch_nodes=len(pads),sym=max(sym,stats.get('sym',0.)),zero=max(zero,stats.get('zero',0.)))
    print('condensed',f,len(term),round(time.monotonic()-START,2),flush=True)
    m=len(pads)
    def eliminate(D):
        return S[:m,:m]-S[:m,m:]@solve(D,S[m:,:m],assume_a='pos')
    yield ('N','none',0,0.),eliminate(S[m:,m:])
    for (loc,size),(ids,w,ml) in lesions.items():
        T=assemble(len(ls),np.searchsorted(ls,cells[ids]),unitK[ids]*w[:,None,None]).toarray()
        for label,delta in [('H',sig[4]-sig[3]),('I',sig[5]-sig[3])]:
            yield (label,loc,size,ml),eliminate(S[m:,m:]+delta*T)

def measurement(S,ct,z,J,stats):
    _,area,mean,patch=ct
    A=S.astype(complex)
    for j,(idx,M) in enumerate(patch):
        A[idx]+=M/z[j]
    # Numerical gauge. Ground one node. Check the discarded equation too.
    b=mean@J
    u=np.zeros(b.shape,complex)
    u[:-1]=solve(A[:-1,:-1],b[:-1],assume_a='sym',check_finite=False)
    residual=np.linalg.norm(A@u-b)/np.linalg.norm(b)
    assert residual<1e-8
    stats['max_residual']=max(residual,stats.get('max_residual',0.))
    V=mean.T@u+(z/area)[:,None]*J
    return V-V.mean(axis=0)

def drift(body,spread):
    rng=np.random.default_rng(73499+body)
    # Exact requested dynamic range on every pattern. Persistent random pad order,
    # perturbed on every frequency and every drive, and independent phase noise.
    logz=rng.uniform(size=20)+rng.normal(size=(2,1,20))*.16+rng.normal(size=(2,10,20))*.09
    logz-=logz.min(axis=2,keepdims=True)
    logz/=logz.max(axis=2,keepdims=True)
    return .0005*float(spread)**logz*np.exp(-1j*np.deg2rad(rng.uniform(5,60,(2,10,20))))

def run(body,n,target,radial=2):
    global START
    START=time.monotonic()
    data=mesh(body,n,radial)
    xyz,tri,cells,region,vol,unitK,stats=data
    q,jitter=pads(body)
    ct=contacts(xyz,tri,q)
    stats.update(pad_centers_mm=q.tolist(),placement_error_mm=jitter.tolist(),area_mm2=(1e6*ct[1]).tolist())
    lesions=lesion_data(xyz,cells,region,vol)
    print('mesh',body,n,len(xyz),len(tri),len(cells),len(ct[0]),round(time.monotonic()-START,2),flush=True)
    z=np.array([drift(body,spread) for spread in (100,1000)])
    fixed=np.full(20,.5)*np.exp(-1j*np.pi/6)
    fixed[0]*=.001
    raw=np.empty((2,13,2,10,20),complex)
    R=np.empty((13,2,20,20),complex)
    for fi in range(2):
        meta=[]
        for row,(rec,S) in enumerate(lesion_schurs(data,ct,lesions,fi)):
            meta.append(rec)
            R[row,fi]=measurement(S,ct,fixed,P,stats)
            assert np.linalg.norm(R[row,fi]-R[row,fi].T)/np.linalg.norm(R[row,fi])<1e-10
            for k in range(2):
                for di in range(10):
                    raw[k,row,fi,di]=measurement(S,ct,z[k,fi,di],I[di,:,None],stats).ravel()
    target=Path(target)
    target.mkdir(exist_ok=True,parents=True)
    label,loc,size,ml=zip(*meta)
    center=np.array([CENTERS.get(l,np.zeros(3)) for l in loc])
    np.savez_compressed(target/f'body{body}.npz',U=raw,R=R,z=z,fixed=fixed,
             label=label,location=loc,volume=size,actual_ml=ml,center=center)
    stats['seconds']=time.monotonic()-START
    (target/f'body{body}.json').write_text(json.dumps(stats,indent=2)+'\n')
    print('finished',body,n,round(stats['seconds'],2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--body',type=int,default=0)
    p.add_argument('--n',type=int,default=18)
    p.add_argument('--radial',type=int,default=2)
    p.add_argument('--target',default='runs')
    args=p.parse_args()
    run(args.body,args.n,args.target,args.radial)

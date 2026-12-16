"""Compare the condensed solver to an uncondensed complex FEM system."""
from head import *

def audit(target):
    b=0
    n=18
    xyz,tri,cells,region,vol,unitK,stats=mesh(b,n,2)
    q,_=pads(b)
    ct=contacts(xyz,tri,q)
    ns,area,mean,patch=ct
    lesions=lesion_data(xyz,cells,region,vol)
    with np.load(Path(target)/'scans.npz') as f:
        record=7  # 10 mL deep H
        fi=1
        di=0
        assert f['body'][record]==b and f['label'][record]=='H'
        assert f['location'][record]=='deep' and f['volume'][record]==10
        z=f['z'][record,fi,di]
        actual=f['U'][record,fi,di]
    ids,w,_=lesions['deep',10]
    sig=SIG[fi]
    sigma=sig[region]
    sigma[ids]+=(sig[4]-sig[3])*w
    K=assemble(len(xyz),cells,unitK*sigma[:,None,None])
    # Rebuild the uneliminated weak system independently, with CEM boundary
    # bilinear form evaluated for the complete set of surface triangles.
    nodes=[]
    blocks=[]
    B=bary(16)
    v=xyz[tri]
    A=norm(np.cross(v[:,1]-v[:,0],v[:,2]-v[:,0]))*5e-7
    C=np.column_stack([B,-np.ones(len(B))])
    for j in range(20):
        rc=norm(v.mean(1)-q[j])
        f=np.flatnonzero(rc<28)
        inside=norm(B@v[f]-q[j])<=12
        blocks.append((C.T@(inside[:,:,None]*C))*(A[f,None,None]/(len(B)*z[j])))
        nodes.append(np.column_stack([tri[f],np.full(len(f),len(xyz)+j)]))
    L=sp.block_diag([K,sp.csc_matrix((20,20))],format='csc')+assemble(len(xyz)+20,np.vstack(nodes),np.vstack(blocks))
    J=np.r_[np.zeros(len(xyz)),I[di]]
    A=L[:-1,:-1]
    idx=order(A)
    lu=splu(A[idx][:,idx],permc_spec='NATURAL',diag_pivot_thresh=0.,options={'Equil':False,'SymmetricMode':True})
    V=np.zeros(len(xyz)+20,complex)
    V[idx]=lu.solve(J[idx].astype(complex))
    V-=V[-20:].mean()
    rel=norm(V[-20:]-actual)/norm(actual)
    assert rel<1.e-9
    resid=norm(L@V-J)/norm(J)
    assert resid<1.e-9
    report=dict(record=record,frequency_index=fi,drive_index=di,uncondensed_size=len(V),
             relative_full_equation_residual=resid,relative_voltage_difference=rel)
    Path(target,'audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--target',default='.')
    audit(p.parse_args().target)

"""Conditional design comparison only. No clinical use. Run from this directory."""
import sys, time, csv, json, argparse, resource
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'truth'))
import head as h
import numpy as np
from scipy.linalg import solve, helmert
from numpy.linalg import norm
from scipy.optimize import brentq
h.START=time.monotonic()
Q=np.array([helmert(18)@np.eye(20)[idx] for idx in h.PASS])
I=h.I
RHO=.00025   # ohm m^2  = 0.5 mOhm m^2 * cos(60 degrees)
def metrics(a): return [float(np.min(a)),float(np.median(a)),float(np.max(a))]

def seams(xyz,tri,q,samples):
    # Keep the same 16 physical tiles at every wiring level.
    B=h.bary(samples)
    v=xyz[tri]
    A=h.norm(np.cross(v[:,1]-v[:,0],v[:,2]-v[:,0]))*5e-7
    data=[]
    for c in q:
        f=np.flatnonzero(h.norm(v.mean(1)-c)<12+h.norm(v-v.mean(1,keepdims=True)).max()+1e-8)
        normal=h.unit(c/h.AXES**2)
        u=h.unit(np.cross(normal,[0.,0.,1.]))
        d=(B@v[f])-c
        xy=d@np.array([u,np.cross(normal,u)]).T
        valid=(h.norm(d)<=12)&(np.abs(xy[...,None]-np.array([-6,0,6])).min(axis=(-1,-2))>.375)
        tile=np.floor((xy+12)/6).astype(int)
        tile=tile[:,:,0]*4+tile[:,:,1]
        ok=valid.any(1)
        ids,loc=np.unique(tri[f[ok]].ravel(),return_inverse=True)
        M=[]
        for t in range(16):
            w=valid&(tile==t)
            block=(B.T@(w[ok,:,None]*B))*(A[f[ok],None,None]/len(B))
            m=h.assemble(len(ids),loc.reshape(-1,3),block).toarray()
            assert m.sum()>0
            M.append(m)
        data.append((ids,np.array(M)))
    ids=np.unique(np.concatenate([s for s,m in data]))
    return ids,[(np.searchsorted(ids,s),m) for s,m in data]

def wire(raw,side):
    ids,data=raw
    n=side**2
    g=np.arange(16).reshape(4,4)
    blocks=g.reshape(side,4//side,side,4//side).transpose(0,2,1,3).reshape(n,-1)
    B=np.zeros((len(ids),20*n))
    area=np.zeros(20*n)
    M=[]
    for e,(idx,mats) in enumerate(data):
        for t,block in enumerate(blocks):
            index=e*n+t
            m=mats[block].sum(0)
            b=m.sum(1)
            area[index]=a=b.sum()
            B[idx,index]=b/a
            M.append((np.ix_(idx,idx),m-np.outer(b,b)/a))
    T=np.repeat(np.eye(20),n,axis=0)*(area/np.repeat(area.reshape(20,n).sum(1),n))[:,None]
    return B,area,M,T

def gap_and_radius(S,ct,rho):
    B,area,M,T=ct
    J=(B@T@h.P)[:-1]
    A=S.copy()
    for idx,m in M: A[idx]+=m/rho
    def response(K):
        out=J.T@solve(K[:-1,:-1],J,assume_a='pos')
        return .5*(out+out.T)
    G=response(S)
    D=G-response(A)
    assert np.linalg.eigvalsh(D).min()>-1e-9
    return G,D

def data(G):
    return np.einsum('dab,bc,dc->da',Q,G,I)

def ellipsoid(G,D):
    return data(G-.5*D),np.einsum('da,ab,db->d',I,D,I)[:,None,None]*(Q@D@Q.transpose(0,2,1))*.25

def trial(S,ct,z):
    B,area,M,T=ct
    yy=[]; vd=[]; power=[]; peakJ=[]
    for i,q,zd in zip(I,Q,z):
        A=S.astype(complex)
        for ze,(idx,m) in zip(zd,M): A[idx]+=m/ze
        j=T@i
        u=solve(A[:-1,:-1],(B@j)[:-1],assume_a='sym')
        V=B[:-1].T@u+j*zd/area
        yy.append(q@T.T@V)
        vd.append(np.max(np.abs(V[:,None]-V)))
        power.append(np.real(j@V))
        peakJ.append(np.max(np.abs(j)))
    return np.stack(yy),max(vd),max(power),max(peakJ)

def distance(delta,A,B):
    # Orthogonal projection onto an enclosing ellipsoid, then evaluate
    # the exact support functions in that direction. Zero is inconclusive.
    k,U=np.linalg.eigh(2*(A+B))
    assert k[0]>0
    d=U.T@delta
    if (d*d/k).sum()<=1: return 0.
    eq=lambda t: np.sum(k*(d/(k+t))**2)-1
    root=brentq(eq,0,norm(d)*np.sqrt(k[-1])*2,xtol=1.e-29)
    w=U@(d/(k+root))
    w/=norm(w)
    return max(0.,w@delta-np.sqrt(w@A@w)-np.sqrt(w@B@w))

def run(n,samples,count,out):
    out.mkdir(exist_ok=True,parents=True)
    mesh=h.mesh(0,n,2)
    xyz,tri,cells,region,vol,unitK,stats=mesh
    raw=seams(xyz,tri,h.pads(0)[0],samples)
    wires={s:wire(raw,s) for s in [1,2,4]}
    stats.update(contact_floor_ohm_m2=RHO,physical_seam_mm=.75,
                 quadrature_per_face=samples**2,contact_nodes=len(raw[0]),
                 footprint_area_mm2=metrics(1.e6*wires[1][1]),
                 individual_tile_area_mm2=metrics(1.e6*wires[4][1]))
    les={k:v for k,v in h.lesion_data(xyz,cells,region,vol).items() if k[1]==20}
    stats['ml']={k[0]:v[2] for k,v in les.items()}
    schurs={(tag,loc):S for (tag,loc,_,_),S in h.lesion_schurs(mesh,raw,les,0)}
    pairs=[]; trials=[]
    deltas={}
    previous={}
    for side,ct in wires.items():
        print('Wiring',side,'by',side,flush=True)
        for rho in [RHO,.0025,.025,.05,.1,.25,.5,1.,2.5,5.,10.]:
            fwd={}
            for rec,S in schurs.items():
                G,D=gap_and_radius(S,ct,rho)
                if (rho,rec) in previous:
                    g,d=previous[rho,rec]
                    assert norm(g-G)<1e-8
                    assert np.linalg.eigvalsh(d-D).min()>-1.e-8
                previous[rho,rec]=G,D
                center,shape=ellipsoid(G,D)
                fwd[rec]=center,shape,data(G)
            for loc in ('cortical','deep'):
                ca,A,Ga=fwd['H',loc]; cb,B,Gb=fwd['I',loc]
                apart=np.array([distance(d,a,b) for d,a,b in zip(ca-cb,A,B)])
                signal=norm(Ga-Gb)
                deltas[loc]=signal
                rms=lambda x: x/np.sqrt(Ga.size)*1.e6
                baseline=max(norm(Ga),norm(Gb))
                # Common midpoint of the two noiseless contact ellipsoids?
                gauge=max(np.sqrt(v@solve(M,v,assume_a='pos')) for d,a,b in zip(ca-cb,A,B)
                           for v,M in [(.5*d,a),(.5*d,b)])
                rad=lambda E: np.sqrt(np.linalg.eigvalsh(E)[:,-1].sum())
                noise=norm(apart)/2
                area0=wires[1][1]
                burden=np.max(np.sum(np.abs(I)/area0,axis=1))*(rho-RHO)
                pairs.append(dict(groups_per_pad=side**2,rho_ohm_m2=rho,location=loc,
                    max_series_burden_V=burden,
                    reference_rms_uV=rms(baseline),HI_gap_rms_uV=rms(signal),HI_center_rms_uV=rms(norm(ca-cb)),
                    H_contact_radius_rms_uV=rms(rad(A)),I_contact_radius_rms_uV=rms(rad(B)),
                    midpoint_gauge_max=gauge,
                    ideal_gap_required_dB=20*np.log10(2*baseline/signal),
                    witness_noise_radius_rms_uV=rms(noise),
                    witness_sufficient_dB=20*np.log10(baseline/noise) if noise>1.e-14 else ''))
            if rho in [RHO,.25,2.5]:
                hrec=('N','none')
                S=schurs[hrec]
                c,E,y0=fwd[hrec]
                for seed in range(count if rho==RHO else 2):
                    z0=h.drift(2900+seed,1000)[0]+(rho-RHO)
                    # Each footprint keeps its own contact for the fair comparison.
                    z=np.repeat(z0,side**2,axis=-1)
                    assert z.real.min()>=rho-1.e-15
                    y,V,P,J=trial(S,ct,z)
                    delta=y-c
                    ratio=max(np.sqrt((d.conj()@solve(a,d,assume_a='pos')).real) for d,a in zip(delta,E))
                    assert ratio<=1+1.e-8
                    trials.append(dict(groups_per_pad=side**2,rho_ohm_m2=rho,draw=seed,
                        contact_gap_shift_rms_uV=norm(y-y0)/np.sqrt(y.size)*1.e6,
                        shift_per_cortical_HI=norm(y-y0)/deltas['cortical'],
                        shift_per_deep_HI=norm(y-y0)/deltas['deep'],
                        max_pair_voltage_V=V,max_real_VI_mW=1.e3*P,peak_group_current_uA=1.e6*J,
                        maximum_ellipsoid_gauge=ratio))
    for name,records in [('pairs',pairs),('drift',trials)]:
        with open(out/(name+'.csv'),'w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(records[0]))
            w.writeheader(); w.writerows(records)
    (out/'mesh.json').write_text(json.dumps(stats,indent=2)+'\n')
    print(stats)
    print('Peak RSS',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',default=16,type=int)
    p.add_argument('--samples',default=36,type=int)
    p.add_argument('--count',default=12,type=int)
    p.add_argument('--out',default=Path('main'),type=Path)
    args=p.parse_args()
    run(args.n,args.samples,args.count,args.out)

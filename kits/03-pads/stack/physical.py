"""Truth forward circuit, assembled independently by branch stamping.
No input from the inverse, pinv, nominal atlas, or sensitivity formulas.
"""
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu

ROOT=Path(__file__).resolve().parent

def stamp(edges,n):
    u,v,y=zip(*edges)
    r=np.array(u,dtype=int);s=np.array(v,dtype=int);g=np.array(y,dtype=complex)
    A=coo_matrix((np.r_[g,g,-g,-g],(np.r_[r,s,r,s],np.r_[r,s,s,r])),shape=(n,n)).tocsc()
    return A[:-1,:-1] # grounded interior node, index n-1

def simulate(seed,label,site,corner,ratio):
    rng=np.random.default_rng(seed)
    tau=[.75,1.25,rng.uniform(.75,1.25)][corner]
    lo,hi={'ok':(1.,1.),'loss':(.05,.2),'shunt':(5.,15.)}[label]
    u=[lo,hi,rng.uniform(lo,hi)][corner]
    # Probe terminals 0..15 and stack nodes 16..79
    k=80
    edges=[]
    def branch(a,b,G):
        nonlocal k
        shift=rng.choice([-1.,1.]) if corner!=2 else rng.uniform(-1.,1.)
        g=G*(1+.001*shift)/tau
        share=rng.uniform(.3,.7)
        edges.extend([(a,k,g/share),(k,b,g/(1-share))])
        k+=1
    site=tuple(site)
    for i in range(64):
        x,y,z=i%4,(i//4)%4,i//16
        g=[1,4,8,64][z]; a=i+16
        if x<3: branch(a,a+1,g)
        if y<3: branch(a,a+4,g)
        if z<3: branch(a,a+16,[20,18,16][z]*(u if site==(x,y,z) else 1.))
        if x<3 and y<3:
            # Two unmodeled diagonal parasitic links per plaquette.
            for s,t in [(a,a+5),(a+1,a+4)]:
                edges.append((s,t,g*rng.uniform(1e-5,4.9e-5)/tau))
    assert k==224
    raw=[]; contacts=[];clean=[]; checks=[];channels=[]
    for a in range(16):
        for b in range(a+1,16):
            if abs(b%4-a%4)+abs(b//4-a//4)!=1: continue
            mag=.01*ratio**(rng.permutation(16)/15)
            Z=mag*np.exp(-1j*rng.uniform(0,np.pi/3,16))
            contacts.append(Z)
            # Four parallel microcontacts between each probe and a metal island.
            probes=[(e,e+16,r/Z[e]) for e in range(16)
                    for r in rng.dirichlet([3.]*4)]
            L=stamp(edges+probes,k)
            I=np.zeros(k-1,dtype=complex)
            I[a]=1;I[b]=-1
            v=splu(L).solve(I)
            checks.append([np.max(abs(L@v-I)), np.max(abs(v[:16]-v[16:32]-I[:16]*Z))])
            raw.append(v[:16])
            rest=[p for p in range(16) if p!=a and p!=b]
            clean.extend(v[rest]-np.mean(v[rest]))
            channels.extend((a,b,p) for p in rest)
    C=np.array(clean)
    assert np.max(checks)<1e-9 and np.max(abs(C.imag))<1e-9
    return np.array(raw),np.array(contacts),C,np.max(checks,axis=0),tau,u,np.array(channels)

def generate():
    raw=[]; Z=[]; truth=[];meta=[];error=[]
    for corner in range(3):
        for i in range(97):
            label='ok' if i==0 else ('loss' if i<=48 else 'shunt')
            idx=(i-1)%48
            site=(-1,-1,-1) if i==0 else (idx%4,idx//4%4,idx//16)
            seed=812000+1000*corner+i
            ratio=100 if corner==0 else 1000
            V,z,C,checks,tau,u,channels=simulate(seed,label,site,corner,ratio)
            raw.append(V);Z.append(z);truth.append(C);error.append(checks)
            meta.append((seed,i,ratio,tau,u))
    np.savez_compressed(ROOT/'measurements.npz',raw=raw,Z=Z,truth=truth,
                        meta=meta,checks=error,channel=channels)
    print(len(meta),'circuits, max linear and contact residuals',np.max(error,axis=0))
    print('max imaginary passive feature',np.max(abs(np.imag(truth))))

if __name__=='__main__': generate()

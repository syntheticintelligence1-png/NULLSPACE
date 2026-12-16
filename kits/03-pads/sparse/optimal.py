"""Prove an exact threshold for two protocols and optimality among ≤3 drives."""
from verify import *
from tight import exact_pair,check_others
from sympy import Matrix
from fractions import Fraction
from math import lcm
from types import SimpleNamespace

def restricted(A,k):
    """Zero-embedded signal norm as in verify.py."""
    I=columns(k)
    B=dict(A)
    for key in ['Y','E']:
        B[key]=np.zeros_like(A[key])
        B[key][:,:,I]=A[key][:,:,I]
    return B

def witness(B,C,h,j,active):
    from tight import matrices
    V,D,U=matrices(B,C,h,j)
    M=np.stack([U,np.r_[np.ones(4,dtype=int),-np.ones(4,dtype=int)]])
    w=C.W[(C.h==h)&(C.j==j)][0]
    for _ in range(3):
        F=(V-D*np.sign(w)[None,:])[:,w!=0]
        t=M[:,active]
        J=F[active]@F[active].T
        L=np.block([[J,t.T],[t,np.zeros((2,2),dtype=object)]])
        sol=Matrix(L.tolist()).inv()[:,len(active)]
        z=np.zeros(8,dtype=object)
        den=lcm(*[int(v.q) for v in sol])
        z[active]=[int(v*den) for v in list(sol)[:len(active)]]
        p=z@V
        w=np.sign(p)*np.maximum(abs(p)-z@D,0)
    return dict(pair=[h,j],z=z.tolist())

def main():
    A=dict(np.load(STACK/'atlas.npz'))
    for n,active,critical in [(3,[0,4,5],[54,55]),(4,[0,1,6],[65,68,77,80])]:
        P=Protocol(A,n)
        C=P.C
        B=restricted(A,P.drives)
        records=[witness(B,C,h,h+16,active) for h in critical]
        scores={exact_pair(B,C,r) for r in records}
        assert len(scores)==1
        exact=next(iter(scores))
        skip={tuple(r['pair']) for r in records}
        lower=check_others(C,exact,skip)
        print(n,'drives. Squared first-contact radius',exact)
        print('radius',float(exact)**.5,'dB',-10*math.log10(float(exact)),'other pairs through ppb',lower)
        if n==3:
            # All but four subsets have overlap witnesses strictly below this
            # rational radius. Check ties by a shared primal-dual witness.
            tied=[]
            for k,h,j,z in json.loads((ROOT/'overlap.json').read_text()):
                I=columns(k)
                Y=A['Y'][[h,j]][:,:,I].reshape(8,-1)
                E=A['E'][[h,j]][:,:,I].reshape(8,-1)
                S=root_rows(Y)+root_rows(E)
                w=np.array(z,dtype=object)
                residual=np.maximum(abs(w[:4]@Y[:4]-w[4:]@Y[4:])-w@(E+1),0)
                if Fraction(int(residual@residual),int(w@S)**2)<exact: continue
                Bt=restricted(A,k)
                Ct=SimpleNamespace(signal=root_rows(Bt['Y'])+root_rows(Bt['E']))
                alternative=dict(pair=[h,j],z=records[0]['z'])
                assert exact_pair(Bt,Ct,alternative)==exact
                tied.append(k)
            assert len(tied)==4 and list(P.drives) in tied
            print('Only patterns possibly tying the proved maximum',tied)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python with assertions enabled')
    A=dict(np.load(STACK/'atlas.npz'))
    certify_minimum(A)
    main()

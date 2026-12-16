"""Exact graph-to-continuum error budget and finite-conductivity collisions."""
from pathlib import Path
import sys, json, math
from fractions import Fraction as Q
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'stack'))
import collisions as c
from envelope import TAU, ETA, RHO, BANDS, SHEET, VIA
from decide import HERE

G0=12_000_000
def sqrtout(r,up=True):
    scale=10**16
    x=math.isqrt(r.numerator*scale**2//r.denominator)
    return Q(x+int(up),scale)

def moments(world):
    # Rational variational bounds constructed from exact graph flows.
    k,t,u,delta=[world[a] for a in ['k','tau','u','delta']]
    a,s=c.exact(world) # also checks admissibility
    U=c.UNIT
    weights=(U+np.array(delta,dtype=object))*c.G*U
    if k:
        ix=96+(k-1)%48
        weights[ix]=weights[ix]//U*u
    L=c.B.T@(weights[:,None]*c.B)
    num,den=c.Matrix(L.tolist()).to_DM().inv_den()
    X=np.array([[int(v) for v in row] for row in num.to_Matrix().tolist()],dtype=object)
    den=int(den)
    assert np.array_equal(L@X,den*np.eye(63,dtype=object))
    P=np.vstack([14*c.U,c.V]).astype(object)
    F=(P@X@c.B.T)*weights
    assert np.array_equal(F@c.B,den*P)
    assert (P.sum(axis=1)==0).all()
    # Bound N(D,D) <= (sum f_e^2 + (sum D_j^2)/2)/G0.
    w=2*(F*F).sum(axis=1)+den**2*(P*P).sum(axis=1)
    bound=Q(int(w[:24].repeat(14)@w[24:]),(2*14**2*den**2*G0)**2)
    return a,s,sqrtout(Q(int(a@a),s*s),False),sqrtout(bound)

def main():
    if not __debug__: raise RuntimeError('Run with checks enabled')
    assert list(SHEET)==[1,4,8,64] and list(VIA)==[20,18,16]
    g=max(VIA)*BANDS['shunt'][1]
    fac=(1+ETA)/TAU[0]
    levels=[4*s+sum(v)+14*max(v) for s,v in zip(SHEET,[(20,),(20,18),(18,16),(16,)])]
    assert levels==[304,334,318,496]
    deg=max(levels)*fac
    rho=(g*fac+deg)/G0
    assert rho<=RHO
    print('uniform bound',rho,float(rho),'required',RHO,'node conductance',G0)
    # Any normalized pad density with ||w-1||² <= 3 on its unit face.
    # Use pi² > 9 and 2 sqrt(308/3) < 21.
    upper=2*4*SHEET[0]+g
    assert upper==308 and 4*upper*Q(3,9) < 21**2
    irregular=fac*(g+upper/2+Q(4,9)*3*upper+21)/G0
    assert irregular<RHO
    print('quarter-face bound',irregular,float(irregular))
    for pair in json.load(open(HERE/'pairs.json')):
        a,s,na,da=moments(pair[0])
        b,t,nb,db=moments(pair[1])
        diff=a*t-b*s
        # The exact graph midpoint is also a feasible noisy analog record
        # of both continuum worlds at the displayed relative error.
        r=sqrtout(Q(int(diff@diff),4*s*s*t*t))
        assert min(na-da,nb-db)>0
        eps=max((r+da)/(na-da),(r+db)/(nb-db))
        ppb=math.ceil(10**9*eps)
        assert eps<=Q(ppb,10**9)<Q(1,100)
        print('indices',[p['k'] for p in pair],'node error <=',float(max(da,db)),
              'common midpoint ppb',ppb,'SNR',-20*math.log10(ppb*1e-9))
if __name__=='__main__':main()

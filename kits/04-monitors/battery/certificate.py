"""Analytic continuation is unnecessary. Feasible 1D fields and exact rational bounds."""
from fractions import Fraction as Q
from math import ceil,log10
import json
from pathlib import Path
import sympy as sp
HERE=Path(__file__).resolve().parent
W=Q(1,100) # metre
A=W**2
# All SI. Thickness, electronic and ionic conductivities, volumetric charge transfer conductance.
EL=[(Q('85.2e-6'),Q(215),Q('.0168'),Q('4.41e6')),
    (Q('75.6e-6'),Q('.18'),Q('.0665'),Q('41.67e6'))]
SEP=(Q('12e-6'),Q('.1363'))
CC=[(Q('11.7e-6'),Q('6e7')),(Q('16.3e-6'),Q('3e7'))]
BOND=[Q('2e-6'),Q('1.5e-4')] # specific resistances
low,high=Q('.95'),Q('1.05')
bmin,bmax=Q('.80'),Q('1.20')
d_adc=Q('.05') # ohms, all nonrelative residuals combined
def chain(M,b,vec=False):
    # minimum x'Mx - 2 b'x for a strictly positive definite symmetric integer/rational form
    v=M.inv(method="DM")*b
    assert M*v==b
    return [Q(t) for t in v] if vec else Q((b.T*v)[0])
def elem(m,i,j,k,coupled=False):
    m[i,i]+=k
    m[j,j]+=k
    m[i,j]+=(k/2 if coupled else -k)
    m[j,i]+=(k/2 if coupled else -k)
def variational(t,s,k,g,n):
    h=t/n
    # Feasible flux p on solid, 1-p ionic, -p' volumetric transfer. p(0)=1, p(t)=0.
    M=sp.zeros(n+1)
    b=sp.zeros(n+1,1)
    for i in range(n):
        elem(M,i,i+1,h*(1/s+1/k)/3,True)
        elem(M,i,i+1,1/(g*h))
        b[i]+=h/(2*k)
        b[i+1]+=h/(2*k)
    upper=t/k+Q(M[0,0])-2*Q(b[0])-chain(M[1:n,1:n],b[1:n,:]-M[1:n,0])
    flow=[Q(1)]+chain(M[1:n,1:n],b[1:n,:]-M[1:n,0],True)+[Q(0)]
    exc=sum((x-y)**2 for x,y in zip(flow,flow[1:]))/(g*h)
    ohm=upper-exc
    assert 0<exc<upper
    # Convex thickness penalty. Bound both endpoints separately.
    assert low*ohm+exc/low<=high*upper
    assert high*ohm+exc/high<=high*upper
    # Piecewise-linear solid and ionic potentials. Ground ionic potential at opposite end.
    m=n+1
    L=sp.zeros(m,m)
    C=sp.zeros(m,m)
    for i in range(n):
        elem(L,i,i+1,1/h)
        elem(C,i,i+1,h*g/3,True)
    K=sp.Matrix.vstack(sp.Matrix.hstack(s*L+C,-C),sp.Matrix.hstack(-C,k*L+C))
    v=sp.zeros(2*m,1)
    v[0]=1
    v[-1]=-1
    pot=chain(K[:-1,:-1],v[:-1,:],True)+[Q(0)]
    lower=pot[0]
    assert 0<lower<upper
    return lower,upper,[pot[:m],pot[m:]]
def pattern(e,spread,n):
    # Unit voltage trial varying across the tile. All coefficients are exact rationals.
    down=low/high
    rn=e[0][0]*down
    rp=e[1][0]*down
    dn=BOND[0]/bmax+rn
    dp=dn+SEP[0]/SEP[1]*down
    R=dp+rp+BOND[1]/bmax
    def l2(t,f):
        return t*sum(a*a+a*b+b*b for a,b in zip(f,f[1:]))/(3*(len(f)-1))
    B=Q(0)
    for j,(sign,d) in enumerate([(-1,dn),(1,dp)]):
        for coef,pp in zip(EL[j][1:3],e[j][2]):
            v=[(d+sign*down*x)/R for x in pp]
            assert min(v)>=0 and max(v)<=1
            B+=coef*l2(EL[j][0],v)
    B+=SEP[1]*l2(SEP[0],[dn/R,dp/R])
    B*=high**2
    dg=Q(1,1000)/BOND[1]
    out=[]
    for shape in ['stripe','square']:
        for j in [20,22,24,25,26,27,28,30,33,35,40,45,50,55,60,65,70]:
            width=Q(j,100)*W
            def resistance(r):
                if shape=='stripe':
                    scale=A-width*W+r*W/3
                    grad=W/r
                    area=width*W
                else:
                    scale=A-2*(width-r)**2+(width-4*r/3)**2
                    grad=4*(width-4*r/3)/r
                    area=width**2
                U=scale/R+grad*B+area*dg
                return 1/U-2*spread
            D,r=max((resistance(Q(t,10**6)),t) for t in range(10,10*j*5+1,10))
            if (shape=='stripe' and j==25) or (shape=='square' and j==55):
                assert D*Q(99,100)-d_adc > Q('58.60')
            out.append(dict(type=shape,width_mm=j/10,taper_um=r,lower=float(D)))
    return dict(R0_ohm_m2=float(R),lateral_factor=float(B),patterns=out)
def solve(n=24):
    e=[variational(*v,n) for v in EL]
    core_lo=(sum(v[0] for v in e)+SEP[0]/SEP[1])/A
    core_hi=(sum(v[1] for v in e)+SEP[0]/SEP[1])/A
    # Normalized z map and coefficient variations. pi^2>9.
    bulk_hi=core_hi*high/low
    bulk_lo=core_lo*low/high
    spread=sum((t*high/3+W**2/(9*t*low))/(s*low*A) for t,s in CC)
    vert=sum(t*high/(s*low*A) for t,s in CC)
    H=bulk_hi+sum(BOND)/(bmin*A)+vert+spread
    L=bulk_lo+sum(BOND)/(bmax*A)-2*spread
    gap=Q(1,1000)
    def severe(f):
        return bulk_lo+BOND[0]/(bmax*A)+BOND[1]/(A*(f*bmax+(1-f)*gap))-2*spread
    z=dict(core_ohm=[float(core_lo),float(core_hi)],bulk_ohm=[float(bulk_lo),float(bulk_hi)],
           collector_shift_ohm=float(spread),collector_vertical_ohm=float(vert),healthy=[float(L),float(H)],
           n=n,critical=[])
    for f in [Q(1,5),Q(1,10),Q(1,12),Q(1,16),Q(1,20),Q(1,32)]:
        D=severe(f)
        r=(D-H-2*d_adc)/(D+H)
        z['critical'].append(dict(area=str(f),damage_lower=float(D),rho=float(r),
                 dB=None if r<=0 else -20*log10(float(r))))
    D=severe(Q(1,16))
    for db,eps in [(40,Q(1,100)),(50,Q(3163,1000000)),(60,Q(1,1000))]:
        R=H*(1+eps)+d_adc
        S=D*(1-eps)-d_adc
        if S>R:z['threshold_%d'%db]=[float(R),float(S)]
    assert H*Q(101,100)+d_adc<Q('58.60')
    assert H*Q(1001,1000)+d_adc<Q('58.03')<severe(Q(1,10))*Q(999,1000)-d_adc
    # Intermediate defects. Common scalar with real, finite 1 GOhm input load.
    CUT=Q(2,25)
    base=core_lo+sum(BOND)/A-2*spread
    hi=(core_hi+sum(BOND)/A)/(1-CUT)+2*vert+4*spread
    # Quarter-face 1e-5 ohm m^2 external contacts before uniform scaling.
    drive=(core_hi+sum(BOND)/A)/(1-CUT)+4*vert+9*spread+8*Q(1,10**5)/A
    assert drive<100
    # For all cases y(t)=T/(t+Y*D) passes through 54.5 ohms.
    assert hi/high<Q('54.5')<base/(low+Q('1e-9')*drive)
    z['common_transfer']=dict(damage_area_upper=float(CUT),Tlo=float(base),Thi=float(hi),
            unscaled_driving_bound=float(drive),common=54.5)
    z['patterns']=pattern(e,spread,n)
    return z
if __name__=='__main__':
    if not __debug__:raise RuntimeError("checks required")
    out=solve()
    print(json.dumps(out,indent=2))
    (HERE/'certificate.json').write_text(json.dumps(out,indent=2)+'\n')

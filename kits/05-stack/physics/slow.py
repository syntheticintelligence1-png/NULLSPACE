from flint import arb as R,acb as C,ctx
from itertools import product
ctx.prec=128
def rad(u,v):return R(str(u),str(v))
# Al, Cu and others use effective normalized slowness and impedance
data=[('11.7',8940,4660),('85.2',1579,1625),('12',696,1605),('75.6',2928,1447),('16.3',2700,6250),('25',1400,2300),('40','1.2',343)]
etas=[('0.0005','0.0005'),('0.035','0.01'),('0.035','0.01'),('0.035','0.01'),('0.0005','0.0005'),('0.015','0.005'),('0.025','0.015')]
I=(C(1),C(0),C(0),C(1))
def times(a,b):
    i,j,k,l=a;x,y,z,w=b
    return (i*x+j*z,i*y+j*w,k*x+l*z,k*y+l*w)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def seq(n,m):return sum(([0,1,2,3]+[6]*((m>>i)&1)+[4,5] for i in range(n)),[])[:-1]
def mlayer(i,f):
    d,r,c=data[i]
    t=R(d)*2*R.pi()*f/(c*1000000)
    Z=R(r)*c/40000
    T=t*rad(1,'.0005')*rad(1,'.05' if i==6 else '.01')*rad(1,'.01')
    z=Z*rad(1,'.05')
    eta=rad(*etas[i])
    return T,z,eta
def shear(i,s):return (C(1),C(0,s) if i==1 else C(0),C(0,s) if i==2 else C(0),C(1))
def block(L,f):
    # Compute the difference of the exact stack matrix and one ideal unipotent matrix.
    t=C(0); y=R(0); delta=(t,)*4
    ax=2 if L==[6] else 1
    for i in L:
        T,z,h=mlayer(i,f)
        a=C(T*h,T)
        D=a.cosh()-1
        b=a**3/6+a**5/120
        assert abs(a)<R('.016')
        B=R('.016')**7/5040*2
        S=b+C(R(0,B),R(0,B))+T*h
        p=1/z if ax==2 else z
        u=T*p
        e=[D,z*a.sinh(),a.sinh()/z,D]
        e[ax]=p*S
        # old true = shear(y)+delta; new = shear(u)+e
        delta=add(times(delta,shear(ax,u)),times(add(shear(ax,y),delta),e))
        y+=u
    return [add(shear(ax,t),delta) for t in (y.lower(),y.upper())]

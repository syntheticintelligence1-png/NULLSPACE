"""Optional thin-film heat-exchange law for planar fronts."""
from slow import *
from math import factorial
from functools import lru_cache
def extreme(xs):
    a=min(x.lower() for x in xs);b=max(x.upper() for x in xs)
    return R((a+b)/2,(b-a)/2)
@lru_cache(None)
def film(f,z0=40000):
    freq=R(f)*rad(1,'.0005')
    K=R('1.4')*101325*rad(1,'.02')
    rho=rad('1.2','.06')
    mass=[]; comp=[]
    for j in range(48):
        d=R(38*12+j,0)/12+R(R(1)/24,R(1)/24)
        d/=10**6
        for a in range(16):
            alpha=R(R('20.125')+R(a)/4,R('.125'))/10**6
            s=C(1,1)*(R.pi()*freq/alpha).sqrt()*d/2
            H=1+R('.4')*s.tanh()/s
            mass.append(C(0,2*R.pi()*freq*rho*d/z0))
            comp.append(C(0,2*R.pi()*freq*z0*d/K)*H)
    def box(y):return C(extreme([x.real for x in y]),extreme([x.imag for x in y]))
    return box(mass),box(comp)
def gas(f):
    m,q=film(f)
    u=m*q
    assert abs(u)<R('.001')
    g=2*R('.001')**5/factorial(10)
    zz=C(R(0,g),R(0,g))
    A=sum(u**j/factorial(2*j) for j in range(5))+zz
    B=sum(u**j/factorial(2*j+1) for j in range(1,5))+zz
    return [(A,m*(1+B),C(x,y)+q*B,A)
            for x in (q.real.lower(),q.real.upper()) for y in (q.imag.lower(),q.imag.upper())]
def mech(m,f):
    groups=[[]]
    for i in seq(4,m):
        if i==6:groups.extend([[6],[]])
        else:groups[-1].append(i)
    T=[block(l,f) if l!=[6] else gas(f) for l in groups]
    vals=[]
    for vertices in product(*T):
        p=I
        for q in vertices:p=times(p,q)
        a,b,c,d=p
        e=abs(c)/40
        vals.append((d.real+R(0,e),abs(d)+e))
    return min(v.lower() for v,_ in vals),max(v.upper() for v,_ in vals),max(h.upper() for _,h in vals)
if __name__=='__main__':
    if not __debug__: raise RuntimeError()
    from certify import high_combined,json,ROOT
    for n in [3,4]:
        assert high_combined(n)==json.loads((ROOT/"tables.json").read_text())[str(n)]["high"]
    for m,l,h in [(11,'-2.477','-1.658'),(13,'-1.178','-.560')]:
        a,b,r=mech(m,12000)
        print(m, a,b,r)
        assert R(l)<a and b<R(h) and r<R('2.48')
    assert R('.045')+R('.001')+R('.012')*(1+R('2.525'))/R('.988') <R('.09')

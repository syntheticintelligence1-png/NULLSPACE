"""Direct continuum disk compiler. Requires python-flint. No forward data imports."""
from slow import *
from math import log10
from pathlib import Path
import json,itertools
ROOT=Path(__file__).resolve().parent
S=10**6
def up(x):return int(x.upper().ceil().unique_fmpz())
def encode(z,h):
    a,b=[int((x.mid()*S+R('.5')).floor().unique_fmpz()) for x in (z.real,z.imag)]
    return [a,b,up(h*S+abs(z*S-C(a,b)))]
def co(i,f=350000,sw='.01',wid='.05',ht='.01',lin=False):
    t,r,c=data[i]
    z=R(r)*c/1500000
    tau=2*R.pi()*R(t)*f/(c*1000000)
    w=R(wid); h=R('.05' if i==6 else ht)
    drift=(1+h)*(1+R(sw))*R('1.0005')-1
    eta,sig=map(R,etas[i] if i!=6 else ('.002','.001'))
    if lin:return z,tau,h,w,eta,sig
    t0=C(tau*eta,tau).tanh()
    ang=tau*(1+drift)
    assert ang<R.pi()/2
    e=tau*(drift**2+(sig+(eta+sig)*drift)**2).sqrt()/ang.cos()**2
    return z*t0,t0/z,z*(abs(t0)*w+(1+w)*e),(abs(t0)*w+e)/(z*(1-w))
def step(coef,X,H):
    m,q,em,eq=coef
    a,b=1-(m+q)/2,(m-q)/2
    c,d=-b,2-a
    D=d+c*X; N=a*X+b
    dd=abs(D)**2-abs(c)**2*H**2
    assert dd>0
    y=(N*D.conjugate()-a*c.conjugate()*H**2)/dd
    h=abs(a*d-b*c)*H/dd
    u,v=(abs(1-X)+H)*em/2,(abs(1+X)+H)*eq/2
    den=abs(D)-abs(c)*H-u-v
    assert den>0
    return y,h+(h*(u+v)+abs(1-y)*u+abs(1+y)*v)/den
def compile_high(n=4,f=350000,sw='.01',wid='.05',ht='.01'):
    coeff=[co(i,f,sw,wid,ht) for i in range(7)]
    def face(l):
        x,h=C(0),R(0)
        for j in l:x,h=step(coeff[j],x,h)
        return encode(x,h)
    return [[face(seq(n,m)[::-1]),face(seq(n,m))] for m in range(1<<n)]
def ends(m):return (m&-m,m.bit_length())
def margin(table,condition):
    best=(R(10**12),None)
    for i,j in itertools.combinations(range(len(table)),2):
        if not condition(i,j):continue
        a,b=table[i],table[j]
        sep=max((R((x[0]-y[0])**2+(x[1]-y[1])**2).sqrt()-x[2]-y[2]).lower() for x,y in zip(a,b))
        if sep<best[0]:best=sep,[i,j]
    return best[0]/(2*S),best[1]
def ideal(n,m,f):
    def face(L):
        x=C(0)
        for i in L:
            M,Q,*_=co(i,f)
            x=((2-M-Q)*x+M-Q)/((Q-M)*x+2+M+Q)
        return x
    return [face(seq(n,m)[::-1]),face(seq(n,m))]
def collision():
    a,b=ideal(4,11,350000),ideal(4,13,350000)
    d=[abs(x-y)/2 for x,y in zip(a,b)]
    e=max(d)
    assert R('0.000000789')<e<R('.000000791')
    return dict(worlds=[11,13],nominal=[[str(x) for x in world] for world in [a,b]],common=[str((x+y)/2) for x,y in zip(a,b)],
                first_absolute_noise=str(e),db=-20*log10(float(e)))
def count_range(n,m):
    d=225800*n-25000
    a=m.bit_count()
    return [d*99//100+a*38000-2000,d*101//100+a*42000+2000]
def airproof():
    results={}
    for m in (11,13):
        groups=[[]]
        for i in seq(4,m):
            if i==6:groups.extend([[6],[]])
            else:groups[-1].append(i)
        T=[block(l,12000) for l in groups]
        assert len(T)==7
        a0,b0=('-2.191','-1.452') if m==11 else ('-1.210','-.701')
        vals=[]
        for vertices in product(*T):
            p=I
            for q in vertices:p=times(p,q)
            a,b,c,d=p
            e=abs(c)/40
            value=d.real+R(0,e)
            assert value>R(a0) and value<R(b0)
            assert abs(d)+e<R('2.20')
            vals.append([float(value.lower()),float(value.upper())])
        results[m]=[a0,b0,len(vals),min(x[0] for x in vals),max(x[1] for x in vals)]
    assert R('.012')*(1+R('2.2'))/(1-R('.012'))<R('.039')
    return results
def high_combined(n=4):
    from thermal import film, factorial
    coeff=[co(i) for i in range(7)]
    m,q=film(350000,1500000)
    u=m*q
    assert abs(u)<R('.1')
    b=2*R('.1')**10/factorial(20)
    zz=C(R(0,b),R(0,b))
    A=sum(u**j/factorial(2*j) for j in range(10))+zz
    B=sum(u**j/factorial(2*j+1) for j in range(10))+zz
    M,Q,em,eq=coeff[6]
    assert abs(A)>0
    coeff[6]=(M,Q,max(em.upper(),abs(m*B/A-M).upper()),max(eq.upper(),abs(q*B/A-Q).upper()))
    def face(L):
        x,h=C(0),R(0)
        for j in L:x,h=step(coeff[j],x,h)
        return encode(x,h)
    return [[face(seq(n,m)[::-1]),face(seq(n,m))] for m in range(1<<n)]

def run():
    out={}
    for n in [3,4]:
        table=high_combined(n)
        g,i=margin(table,lambda x,y:ends(x)!=ends(y))
        h,j=margin(table,lambda x,y:ends(x)!=ends(y) and x.bit_count()==y.bit_count())
        print(n,'extremes',float(g),i,'with count',float(h),j)
        assert g>R('.069') and h>R('.14')
        out[n]=dict(high=table,count=[count_range(n,m) for m in range(1<<n)],
            extremes=[str(g),i],joint=[str(h),j])
    out['slow']=airproof()
    out['shield']=collision()
    print(out['slow'],out['shield']['first_absolute_noise'])
    for sw in ('.01','.03','.05'):
        t=compile_high(sw=sw)
        x,_=margin(t,lambda i,j:ends(i)!=ends(j) and i.bit_count()==j.bit_count())
        print('High-only slowness width',sw,'count-conditioned',float(x))
    (ROOT/'tables.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python with assertions')
    run()

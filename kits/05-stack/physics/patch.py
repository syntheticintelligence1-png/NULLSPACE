"""Verified transverse transfer coefficients for a pressure-continuous single-plane fault."""
from certify import *
import math
def mat(i,mode,box=False):
    z,T,h,w,eta,sig=co(i,lin=True)
    factor=R(1,h) if box else R(1)
    t=T*factor; j=R(data[i][0])*factor
    if box:
        t*=rad(1,'.0005')*rad(1,'.01')
        z*=R(1,w);eta=R(eta,sig)
    a=C(t*eta,t)
    k2=sum(k*k for k in mode)*(R.pi()*j/10000)**2
    b=a*a+k2
    assert abs(b)<R('.10')
    rem=2*R('.10')**10/math.factorial(20)
    ball=C(R(0,rem),R(0,rem))
    P=ball+sum(b**j/math.factorial(2*j) for j in range(10))
    Q=ball+sum(b**j/math.factorial(2*j+1) for j in range(10))
    q=Q*(a+k2/a)/z
    return P,Q*z*a,q,P
def mv(M,x):return (M[0]*x[0]+M[1]*x[1],M[2]*x[0]+M[3]*x[1])
def side(L,mode):
    mats=[mat(i,mode) for i in L]
    radm=[[abs(t-u).upper() for t,u in zip(mat(i,mode,True),m)] for i,m in zip(L,mats)]
    x=(C(1),C(1));res=[]
    for i,M in enumerate(mats):
        suffix=I
        h=[R(0),R(0)]
        for r in range(i-1,-1,-1):
            p,q=mv([abs(u) for u in suffix],res[r])
            h[0]+=p;h[1]+=q
            suffix=times(suffix,mats[r])
        res.append(mv(radm[i],[abs(t)+u for t,u in zip(x,h)]))
        x=mv(M,x)
    s=I;err=R(0)
    for r in range(len(L)-1,-1,-1):
        err+=mv([abs(t) for t in s],res[r])[0]
        s=times(s,mats[r])
    return encode(x[0],err)
def run():
    table={}
    for mode in [(1,1),(2,0),(0,2),(2,2)]:
        t=[]
        for j in range(4):
            L=seq(4,0)
            row=[side(L[:6*j+4],mode),side(L[6*j+4:][::-1],mode)]
            t.append(row)
            if mode==(1,1):print(j+1,row)
        table[str(mode)]=t
    (ROOT/'patch.json').write_text(json.dumps(table,indent=2)+'\n')
if __name__=='__main__':run()

def uniqueness():
    # Normalize candidate rows to unit length. The pair has minimum singular
    # value sqrt(1-|<r1,r2>|). Use Frobenius for the two uncertainty rows.
    tab=json.loads((ROOT/'patch.json').read_text())['(1, 1)']
    rows=[]
    for s in tab:
        a,b=[C(*z[:2]) for z in s]
        n=(abs(a)**2+abs(b)**2).sqrt()
        u,v=[R(z[2])/n for z in s]
        rows.append((a/n,b/n,u,v))
    for i,j in itertools.combinations(range(4),2):
        a,b,u,v=rows[i];c,d,p,q=rows[j]
        small=(1-abs(a*c.conjugate()+b*d.conjugate())).sqrt()
        x=(u*u+v*v+p*p+q*q).sqrt()
        k=((abs(a)+abs(b)+u+v)**2+(abs(c)+abs(d)+p+q)**2).sqrt()/(small-x)
        assert small>x and k<R('15.01')
        print('pair',i+1,j+1,'limit',float(k))
if __name__=='__main__':uniqueness()

"""Staggered FV with independent gas heat-diffusion solve. No inverse imports."""
import acoustic as ac
from cases import profile,specimen,factors
from dataclasses import dataclass
from pathlib import Path
import numpy as np
import csv,json,scipy.linalg
BASE=Path(__file__).resolve().parent
@dataclass(frozen=True)
class Film(ac.Medium):
    diffusivity:float
    bulk:float
    def coefficients(self,h,f):
        # Uniform pressure source, zero temperature on the two walls.
        # Dimensionless temperature satisfies -a*u''+iw*u=iw.
        n=16*h; iw=2j*np.pi*f
        r=self.diffusivity*(n/self.dz)**2
        M=np.full((3,n),-r,dtype=complex)
        M[1,:]=2*r+iw;M[1,0]+=r;M[1,-1]+=r
        u=scipy.linalg.solve_banded((1,1),M,np.full(n,iw))
        return self.dz/self.refine(h),iw*self.rho,iw*(1.4-.4*u.mean())/self.bulk
def stack(m,i):
    L,_=specimen(m,i)
    g=iter([factors(i)[r,4] for r in range(4) if (m>>r)&1])
    out=[]
    for j in L:
        if j.name!='air':
            out.append(j);continue
        d,z,s,a=next(g)
        out.append(Film('air',j.dz,1.2*(1+.05*z),343,0,(22+2*a)*1e-6,1.4*101325*(1+.02*s)))
    return out
def sample(n,h,F,m,i):
    ac.Z0=410. if F==12000 else 1.5e6
    P=ac.problem(stack(m,i),n,h,F)
    zeros=np.zeros((n,n));v=[];errs=[]
    for side in range(2 if F!=12000 else 1):
        q=profile(n,side,0,i)
        a,b,E=ac.scatter(P,q if not side else zeros,zeros if not side else q)
        errs.append(E['error'])
        if F==12000:
            v.append((q-a).mean()/b.mean());v.append(0j)
        else:v.append(ac.observe(b if side else a,profile(n,side,1,i)))
    return [n,h,F,m,i,P[2],v[0].real,v[0].imag,v[1].real,v[1].imag,max(errs)]
def main():
    last={};delta={};cells=0;num=0
    with (BASE/'heat.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('n,h,hz,mask,variant,cells,left_re,left_im,right_re,right_im,error'.split(','))
        for n,h in ((64,1),(128,2),(256,4)):
            for F in (12000,350000):
                D=[]
                for m in ((11,13) if F==12000 else range(16)):
                    for i in range(5 if n<256 else 1):
                        row=sample(n,h,F,m,i)
                        w.writerow(row);num+=1
                        v=np.array(row[6:10]).reshape(2,2)
                        k=F,m,i
                        if k in last:D.append(np.linalg.norm(v-last[k],axis=1).max())
                        last[k]=v;cells=max(cells,row[5])
                if D:delta[f'{n} {F}']=float(max(D))
                f.flush()
    report=dict(rows=num,max_cells=cells,change=delta)
    print(report)
    (BASE/'heat.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()

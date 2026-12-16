"""Independent truth records, signed worst-direction replays and timing."""
from readout import *
import time,csv,statistics,platform
from collections import Counter,defaultdict
HERE=ROOT/'engine'
def rows(name):
    with open(ROOT/'transport'/name) as f:return list(csv.DictReader(f))
def val(r,k):return complex(float(r[k+'_re']),float(r[k+'_im']))
def iq(x):return (round(S*x.real),round(S*x.imag))
def mid(e):return complex(e[0],e[1])/S
def unit(z):return z/abs(z) if z else 1.
def ideal_y(r):return val(r,'left'),val(r,'right')
def air_tests():
    out=defaultdict(list)
    for r in rows('air_12000.csv'):
        if r['tx']!='L':continue
        m=int(r['mask']);i=int(r['variant'])
        x,y=val(r,'zvL'),val(r,'zvR')
        z=x/y
        assert abs(z-val(r,'ratio'))<1.e-9
        for db,E in NOISE.items():
            e=E/S
            for sign in (-1,1):
                a=x+sign*y*(e+.001999)
                b=y*(1+sign*(e+.001999))
                v=round(S*((a/b).real+sign*.0449))
                assert abs(v/S-z.real)<=.09
                assert (-2567000<=v<=-1362000 if m==11 else -1300000<=v<=-470000)
                out[(m,i,db,sign)].append(v)
    assert sum(map(len,out.values()))==1920
    return out
def high(air):
    ctr=Counter(); benchmark=[]
    out=[]
    for n,name in ((3,'three_350000.csv'),(4,'profiles_350000.csv')):
        tab=DATA[str(n)]
        for j,r in enumerate(rows(name)):
            m=int(r['mask']);scenario=r['scenario'];i=int(r['variant'])
            z=ideal_y(r)
            if scenario!='facial':
                if scenario=='aperture':
                    assert float(r['rms'])>.15
                    assert full(n,*map(iq,z))[0]=='INVALID'
                else:assert scenario=='twin'
                ctr['control '+scenario]+=1
                ctr['control forced '+scenario+' '+full(n,*map(iq,z),db=50,qualified=True,closed=True)[0]]+=1
                continue
            assert float(r['rms'])<=.15
            for t,b in zip(z,tab['high'][m]):assert abs(t-mid(b))<=(b[2]+22500)/S
            for db,e in NOISE.items():
                for sign in (-1,1):
                    pair=tuple(iq(t+unit(t-mid(b))*sign*(15998+e)/S) for t,b in zip(z,tab['high'][m]))
                    thickness=tab['count'][m][int(sign>0)]
                    base=n,pair[0],pair[1],thickness
                    kw=dict(db=db,qualified=True,closed=True)
                    ans,opts=full(*base,**kw)
                    assert m in opts
                    ctr[str(n)+' high+caliper '+ans]+=1
                    low=None
                    if ans=='AMBIGUOUS':
                        assert n==4 and opts==(11,13)
                        low=air[m,i,db,sign][-1]
                    final,ids=full(*base,low,**kw)
                    assert final=='UNIQUE' and ids==(m,)
                    assert full(*base,low,db=db,qualified=True)[0]=='COMPATIBLE_ONLY'
                    assert full(*base,low,db=db)[0]=='INVALID'
                    ctr[str(n)+' complete '+final]+=1
                    out.append([n,j,m,db,sign,*pair[0],*pair[1],thickness,ans,low,ids[0]])
                    if n==4 and db==50:benchmark.append((*base,low))
    with open(HERE/'signed.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow('n,row,mask,db,sign,li,lq,ri,rq,thickness_nm,before_air,air_ppm,decoded'.split(','));w.writerows(out)
    return dict(ctr),benchmark
def mode_tests():
    data=defaultdict(list)
    for r in rows('modes_350000.csv'):
        if r['i']==r['j']=='1':
            data[int(r['n']),int(r['mask']),int(r['variant'])].append(ideal_y(r))
    assert len(data)==120
    ctr=Counter();out=[];benchmark=[];small=1.
    for (n,m,i),pairs in data.items():
        assert len(pairs)==2
        if m:
            j=m.bit_length()-1
            a,b=[mid(w) for w in PATCH[j]]
            small=min(small,max(math.hypot(abs(l),abs(r)) for l,r in pairs))
        for db,E in NOISE.items():
            for sign in (-1,1):
                p=[]
                for l,r in pairs:
                    delta=sign*(E+4998)/S
                    if m:
                        # maximize the residual of the true candidate in this shot
                        w=unit(a*l-b*r)
                        l+=delta*w*unit(a).conjugate()
                        r-=delta*w*unit(b).conjugate()
                    else:l+=delta;r-=delta
                    p.append((iq(l),iq(r)))
                status,z=patch(tuple(p),db=db,qualified=True,closed=True)
                assert m in z
                assert status!='UNIQUE' or z==(m,)
                assert not m or patch(tuple(p),db=db,qualified=True)[0]=='COMPATIBLE_ONLY'
                ctr[('%d '%db)+('twin ' if m else 'null ')+status]+=1
                out.append([n,m,i,db,sign,status,' '.join(map(str,z))])
                if db==50:benchmark.append(tuple(p))
    with open(HERE/'patch.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow('n,mask,variant,db,sign,status,matches'.split(','));w.writerows(out)
    return dict(ctr),benchmark,small

def speed(name,f,t):
    d=[]
    for j in range(3500):
        p=t[j%len(t)]
        start=time.perf_counter_ns()
        f(p)
        dt=time.perf_counter_ns()-start
        if j>=500:d.append(dt/1e6)
    d.sort()
    return dict(name=name,median=statistics.median(d),p95=d[2849],max=max(d),unit='ms')
def main():
    if not __debug__:raise ValueError()
    m,b=high(air_tests())
    a,t,h=mode_tests()
    r=dict(main=m,patch=a,min_twin_pair=h)
    print(json.dumps(r,indent=2))
    (HERE/'summary.json').write_text(json.dumps(r,indent=2)+'\n')
    times=dict(python=platform.python_version(),main=speed('full',lambda p: full(*p,db=50,qualified=True,closed=True),b),
               patch=speed('patch',lambda p:patch(p,db=50,qualified=True,closed=True),t))
    print(times)
    (HERE/'speed.json').write_text(json.dumps(times,indent=2)+'\n')
if __name__=='__main__':main()

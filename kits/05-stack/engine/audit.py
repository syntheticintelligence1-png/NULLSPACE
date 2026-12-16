"""Integration checks for the thermal data, product enclosures and family router."""
from replay import *
from itertools import combinations
def thermal():
    rr=rows('heat.csv')
    low={(x['n'],x['variant'],int(x['mask'])):val(x,'left') for x in rr if x['hz']=='12000'}
    assert len(low)==22
    c=Counter()
    for r in rr:
        if r['hz']!='350000':continue
        m=int(r['mask'])
        z=ideal_y(r)
        table=DATA['4']
        for t,b in zip(z,table['high'][m]):
            assert abs(t-mid(b))<=(b[2]+22500)/S
        for db,e in NOISE.items():
            for sign in (-1,1):
                pair=tuple(iq(t+unit(t-mid(b))*sign*(15998+e)/S) for t,b in zip(z,table['high'][m]))
                h=table['count'][m][int(sign>0)]
                st,ids=full(4,*pair,h,db=db,qualified=True,closed=True)
                val0=None
                if m in (11,13):
                    val0=round(S*(low[(r['n'],r['variant'],m)].real+sign*.08999))
                    assert st=='AMBIGUOUS'
                    c['slow']+=1
                res=full(4,*pair,h,val0,db=db,qualified=True,closed=True)
                assert res==('UNIQUE',(m,))
                c['total']+=1
    assert c==dict(slow=220,total=1760)
    return dict(c)
def verify():
    if not __debug__:raise RuntimeError()
    report={'thermal':thermal()}
    for n in (3,4):
        t=DATA[str(n)]
        overlaps=[]
        for i,j in combinations(range(1<<n),2):
            a,b=t['count'][i],t['count'][j]
            if max(a[0],b[0])>min(a[1],b[1]):continue
            assert i.bit_count()==j.bit_count()
            if all((x[0]-y[0])**2+(x[1]-y[1])**2 <= (x[2]+y[2]+97000)**2
                   for x,y in zip(t['high'][i],t['high'][j])):overlaps.append([i,j])
        assert overlaps==([[11,13]] if n==4 else [])
        report['overlap'+str(n)]=overlaps
    assert -1452000+90000<-1210000-90000
    c=Counter()
    with open(HERE/'signed.csv') as f:
        for r in csv.DictReader(f):
            if r['n']!='4':continue
            m=int(r['mask'])
            kw=dict(mean=((int(r['li']),int(r['lq'])),(int(r['ri']),int(r['rq']))),
                    slow_ppm=int(r['air_ppm']) if r['air_ppm'] else None,
                    db=int(r['db']),gauge_ok=True,mean_ok=True,slow_ok=True)
            h=int(r['thickness_nm'])
            a=combined(h,**kw,closed=True)
            if m:
                assert a==('UNIQUE',(('gap',m),))
                assert combined(h,**kw)[0]=='COMPATIBLE_ONLY'
            else:assert a[0]=='NEED_MODE'
            c['planar '+a[0]]+=1
    data=defaultdict(list)
    for r in rows('modes_350000.csv'):
        if r['i']==r['j']=='1':data[r['n'],int(r['mask']),r['variant']].append(ideal_y(r))
    for (_,m,_),pairs in data.items():
        for db,e in NOISE.items():
            for s in (-1,1):
                delta=(e+4998)/S*s
                y=tuple((iq(l+delta),iq(r-delta*1j)) for l,r in pairs)
                h=DATA['4']['count'][0][int(s>0)]
                a=combined(h,pairs=y,gauge_ok=True,mode_ok=True,closed=True,db=db)
                if m:assert a==('UNIQUE',(('patch',m),))
                else:assert a[0]=='AMBIGUOUS' and ('none',0) in a[1]
                assert combined(h,pairs=y,gauge_ok=True,closed=True,db=db)[0]=='INVALID'
                c['patch '+a[0]]+=1
    for r in rows('profiles_350000.csv'):
        if r['scenario']!='twin':continue
        a=combined(878200,mean=tuple(map(iq,ideal_y(r))),mean_ok=True,gauge_ok=True,closed=True)
        assert a[0]=='NEED_MODE'
        c['wrong family '+a[0]]+=1
    assert combined(899000,gauge_ok=True,closed=True)[0]=='OUTSIDE'
    assert combined(878200)[0]=='INVALID'
    report['union']=dict(c)
    print(report)
    (HERE/'integration.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':verify()

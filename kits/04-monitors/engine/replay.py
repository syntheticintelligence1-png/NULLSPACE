from bands import *
import time,platform
def replay():
    d=dict(np.load(HERE.parent/'volume'/'scans.npz'))
    choose=d['kind']=='model'
    assert np.allclose(np.max(abs(d['z']),1)/np.min(abs(d['z']),1),1000.)
    assert np.max(abs(d['compliance'][choose])) < 2251
    totals=[]
    with open(HERE/'trials.csv','w') as f:
        w=csv.writer(f)
        w.writerow(['record','db','sign','ticks','status','assigned','single_mode','truth','kind'])
        for db in [40,45,50,55,60]:
            rules={(float(k),s):compile_rule(k,db,single=s) for k in K for s in [False,True]}
            tracks={}
            for n,v in enumerate(d['loaded']):
                k=d['k'][n]; label=d['label'][n];kind=str(d['kind'][n])
                if choose[n]:
                    l,u=map(float,disk(k,int(label)))
                    assert abs(d['open'][n]-(l+u)/2) <= (u-l)/2+1e-10
                for sign in [-1,1]:
                    x=v + sign*.001*abs(v)
                    y=np.array([round(TICKS*(x.real+sign*(.095+abs(x)*10**(-db/20))))],np.int64)
                    status,ids=rules[k,False](y,contract=True,guard_pass=True)
                    single,alt=rules[k,True](y,contract=True,guard_pass=True,limit=1)
                    assigned=-1 if ids is None else int(ids[0])
                    if choose[n]:
                        assert status=='AMBIGUOUS' or (status=='UNIQUE' and assigned==label)
                        assert db==40 or status=='UNIQUE'
                        assert label!=3 or db==40 or single=='REJECT'
                    key=(kind,status,assigned if kind!='model' and assigned!=-1 else -1,single)
                    tracks[key]=tracks.get(key,0)+1
                    w.writerow([n,db,sign,y[0],status,assigned,single,label,kind])
            totals += [dict(db=db,kind=a,status=b,assigned=c,single=e,count=n) for (a,b,c,e),n in sorted(tracks.items())]
    with open(HERE.parent/'volume'/'bridge.csv') as f:
        rr=list(csv.DictReader(f))
        for r in rr:
            if float(r['Rb'])==10000:
                q=round(float(r['y_real'])*1e9)-5000
                assert not guarded_power(1,np.array([q],np.int64),valid=True)
    (HERE/'totals.json').write_text(json.dumps(totals,indent=2)+'\n')
    for r in totals:
        if r['db']==50 or r['kind']=='model': print(*r.values())
    print('checked paired bridge probes',len(rr))

def arrays():
    rng=np.random.default_rng(420)
    data=dict(np.load(HERE.parent/'volume'/'scans.npz'))
    same=(data['n']==32)&(data['kind']=='model')&(data['k']==8.7)
    v=data['loaded'][same];labels=data['label'][same]
    out=[]
    for N in [8,16,32,64,128]:
        b=schedule(N*N)
        for db in [40,50,60]:
            decode=compile_rule(8.7,db)
            checks=[]
            for j in range(32):
                ids=rng.integers(len(v),size=N*N)
                z=v[ids];truth=labels[ids]
                sign=rng.choice([-1,1],size=N*N)
                x=z+sign*.001*abs(z)
                y=np.rint(TICKS*(x.real+sign*(.095+abs(x)*10**(-db/20)))).astype(np.int64)
                checks.append((y,truth))
                assert decode(y)[0]=='INVALID' and decode(y,contract=True)[0]=='GUARD'
                assert decode(y,contract=True,guard_pass=True,limit=1)[0]=='REJECT'
            q=np.zeros(len(b),np.int64)
            ts=[]
            for step in range(320):
                y,truth=checks[step%len(checks)]
                t=time.perf_counter_ns()
                valid=guarded_power(len(b),q,valid=True)
                r,l=decode(y,contract=True,guard_pass=valid)
                xy=np.stack((l&1,l>>1),axis=-1).reshape(N,N,2)
                dur=time.perf_counter_ns()-t
                assert r=='UNIQUE' and np.array_equal(l,truth)
                if step>=20:ts.append(dur/1e6)
            row=dict(N=N,bits=len(b),db=db,p50_ms=np.median(ts),p95_ms=np.percentile(ts,95),max_ms=max(ts))
            print(row);out.append(row)
    (HERE/'timing.json').write_text(json.dumps(dict(python=platform.python_version(),numpy=np.__version__,data=out),indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    replay()
    arrays()

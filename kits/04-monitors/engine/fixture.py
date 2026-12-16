"""Revision A bench replay. Units and gates defined in README.md. No hardware I/O."""
from bands import *
from functools import lru_cache

@lru_cache(maxsize=10)
def rule(db, single):
    return compile_rule(Q('8.7'),db,single=single)

def inspect(adc,drive_ua,source_uv,powers,*,db=50,qualified=False,
            closed=False,single=False):
    """One M x 2 pair per rail. Columns in positive, negative order.
    Qualified includes every unobserved gate, including the uncertainty bounds
    on source telemetry. Closed is a separate external model-membership claim.
    Returns no locations when that claim is absent.
    """
    if qualified is not True or type(closed)!=bool or type(single)!=bool:
        return 'INVALID',None
    if type(db)!=int or db not in (40,45,50,55,60):return 'INVALID',None
    for t in (adc,drive_ua,source_uv,powers):
        if type(t)!=np.ndarray or t.dtype!=np.int64:return 'INVALID',None
    if adc.ndim!=2 or not len(adc) or adc.shape[1]!=2:return 'INVALID',None
    if adc.shape!=drive_ua.shape or adc.shape!=source_uv.shape:return 'INVALID',None
    bits=(len(adc)-1).bit_length()
    if powers.shape!=(bits,) or (powers < -5000).any():return 'INVALID',None
    if not guarded_power(bits,powers,valid=True):return 'GUARD',None
    if (adc<=-100000).any() or (adc>=100000).any():return 'OVER_RANGE',None
    if (source_uv<=-250000).any() or (source_uv>=250000).any():return 'COMPLIANCE',None
    if (source_uv<-135000).any() or (source_uv>135000).any():return 'FORCE_PATH',None
    # Raw current readings have to be certified within 10 microamperes.
    if ((drive_ua[:,0]<199810)|(drive_ua[:,0]>200190)|
        (drive_ua[:,1]<-200190)|(drive_ua[:,1]>-199810)).any():return 'DELIVERY',None
    # One signed ADC count = 100 nV. One normalized tick = 150 nV.
    # Reversal, divide by two, then round nearest with exact integer arithmetic.
    ticks=(adc[:,0]-adc[:,1]+1)//3
    result,codes=rule(db,single)(ticks,contract=True,guard_pass=True,limit=1 if single else None)
    if result=='UNIQUE' and not closed:
        return ('OUTSIDE_NOMINAL' if np.any(codes) else 'COMPATIBLE_ONLY'),None
    return result,codes

def locations(codes,N):
    """Nominal slot boxes in mm for the stated six mm pitch. IDs, x, y, lower z, upper z."""
    if type(N)!=int or N<1 or codes.shape!=(N*N,) or (codes<0).any() or (codes>3).any():
        raise ValueError()
    j,b=np.where((codes[:,None]&np.array([1,2]))!=0)
    return np.column_stack((j,7+6*(j%N),7+6*(j//N),12+16*b,20+16*b))

def run():
    import time
    if not __debug__:raise ValueError('enable checks')
    d=dict(np.load(HERE.parent/'volume'/'scans.npz'))
    m=(d['kind']=='model')&(d['k']==8.7)&(d['n']==32)
    j=np.flatnonzero(m);n=len(j)
    # Pair two different configurations of the same code, under independent drift.
    alt=np.array([np.roll(j[d['label'][j]==c],1) for c in range(4)])
    a=np.array([j[d['label'][j]==c] for c in range(4)])
    ids=np.stack((a.ravel(),alt.ravel()),axis=1)
    truth=d['label'][ids[:,0]]
    assert len(ids)==256 and np.all(d['label'][ids[:,1]]==truth)
    s=np.array([1,-1])
    p=np.zeros(8,np.int64)
    z=d['loaded'][ids]
    logs=[]
    for db in (40,45,55,60,50):
        for direction in (-1,1):
            ratio=1+.00085*direction
            u=z.real*ratio
            # volts scaled to 0.1 microvolt. 1.375 uV leaves 0.05 uV ADC
            # and 0.075 uV for conversion, exactly the fixed 1.50 uV.
            v=s*(150*(u+direction*abs(z)*ratio*10**(-db/20))+13.75*direction)
            y=np.rint(v).astype(np.int64)
            i=np.tile(s*round(200000*ratio),(n,1)).astype(np.int64)
            src=np.rint(s*(15*ratio*abs(d['compliance'][ids])+50000)).astype(np.int64)
            data=(y,i,src,p)
            assert inspect(*data)[0]=='INVALID'
            assert inspect(*data,qualified=True,db=db)[0]=='OUTSIDE_NOMINAL'
            assert inspect(*data,qualified=True,closed=True,db=db,single=True)[0]=='REJECT'
            status,codes=inspect(*data,qualified=True,closed=True,db=db)
            assert status=='UNIQUE' and np.array_equal(codes,truth)
            xyz=locations(codes,16)
            assert xyz.shape==(256,5)
            for pos,x,r in [(0,-100000,'OVER_RANGE'),(1,199809,'DELIVERY'),(2,250000,'COMPLIANCE'),
                            (2,135001,'FORCE_PATH'),(3,30001,'GUARD'),(3,-5001,'INVALID')]:
                t=[x.copy() for x in data]
                t[pos].flat[0]=x
                assert inspect(*t,qualified=True,closed=True,db=db)[0]==r
            logs.append([db,direction,n,len(xyz)])
    print('PASS',sum(j[2] for j in logs),'signed pairs with different contact states. 60 injected gate failures caught.')
    # Timing includes telemetry screening, two-sign conversion and locations.
    ts=[]
    for h in range(330):
        start=time.perf_counter_ns()
        result,codes=inspect(*data,qualified=True,closed=True,db=db)
        xyz=locations(codes,16)
        dt=time.perf_counter_ns()-start
        assert result=='UNIQUE' and len(xyz)==256
        if h>=30:ts.append(dt*1e-6)
    print('16x16,',db,'dB, 256 active windows. Median/p95/max ms',np.percentile(ts,[50,95,100]))
if __name__=='__main__':run()

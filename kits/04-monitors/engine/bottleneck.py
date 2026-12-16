"""An uncoded W pillar in bare silicon. All calculations in R*=27 milliohm units."""
from bands import Q,ppb,HERE,TICKS,ALPHA,FIXED,csv
from math import log10,hypot
from collections import Counter
K=Q('3.132')
SENSE=Q(6400,3)
R=Q(100000)
T=Q('2.646')/K
CUT=Q('25.20')
U=(22+2/K)*Q('1.05')+Q('2.912')/K
def bound(f=Q('0.4'),length=4):
    # Slope over the selected z set is .95/f. Elsewhere use .95 times nominal.
    s=Q('.95')
    g2=s**2*(24-length+length/f**2)
    penalty=Q(54,10**7)*(Q(16,3)+6*Q(24**2,9))*g2
    assert penalty<=Q('.086') and 0<f<=1
    L=s*(22+2/K+length*(1/f-1))-Q('.086')-T
    y=L*R/(R+2*L+4*T+SENSE)
    return penalty,L,y
def limits():
    p,l,Y=bound()
    assert p==Q('.08538372') and l>26
    h=(1+ALPHA)*U
    a=(1-ALPHA)*Y
    e=(a-h-2*FIXED)/(a+h)
    print('P <=',float(p),'L >=',float(l),'|Y| >=',float(Y))
    print('Touch radius',e,'dB',-20*log10(float(e)))
    for db in (40,45,50,55,60):
        eps=ppb(db)
        low=a*(1-eps)-FIXED
        high=h*(1+eps)+FIXED
        assert high<CUT<low
        print(db,'dB',float(high),'<',float(CUT),'<',float(low))
    assert Q(3,8)+Q(5,8)*Q(54,10**7)*Q('.95')<Q(2,5)
    assert Q('0.0001')*Q('.027')/100==Q(27,10**9)
    assert Q('.027')*CUT==Q('.68040')
def inspect(magnitude_ticks,*,qualified=False,clipped=False):
    """One pillar. The hardware and individual geometry contract is external."""
    if clipped is not False:return 'RANGE_FAULT'
    if qualified is not True or type(magnitude_ticks)!=int or magnitude_ticks<0:return 'INVALID'
    if 27*magnitude_ticks>=2_000_000:return 'RANGE_FAULT'
    if magnitude_ticks>2520:return 'OUTSIDE_NOMINAL'
    return 'COMPATIBLE_ONLY'
def replay():
    summary=Counter()
    for path in ('neck.csv','neck_p1.csv'):
        rows=list(csv.DictReader(open(HERE.parent/'volume'/path)))
        assert len(rows)==(28 if path=='neck.csv' else 21)
        for t in rows:
            if path=='neck.csv':
                shape=t['shape']
                Y=float(t['loaded'])
                o=float(t['open'])
                force=abs(float(t['force_self'])-o*Y/1e5)
            else:
                shape=t['case']
                Y=hypot(float(t['loaded_re']),float(t['loaded_im']))
                force=hypot(float(t['compliance_re']),float(t['compliance_im']))
            kind='intact' if shape in ('intact','clean') else 'minor' if shape in ('small','mild') else 'severe'
            if kind=='severe':assert Y>=float(bound()[2])
            if kind=='intact':assert Y<=float(U)
            for db in (40,45,50,55,60):
                for sign in (-1,1):
                    x=Y*(1+sign*.001)*(1+sign*10**(-db/20))+sign*.095
                    # Combined residual .095 includes demodulator and ADC errors.
                    tick=round(TICKS*x)
                    clip=force*2.7e-6*(1+sign*.001)>=.25 or abs(x)*2.7e-6>=.002
                    result=inspect(tick,qualified=True,clipped=clip)
                    if kind=='intact':assert result=='COMPATIBLE_ONLY'
                    if kind=='severe':
                        assert result in ('OUTSIDE_NOMINAL','RANGE_FAULT')
                        if result=='RANGE_FAULT':assert shape=='shift'
                    summary[path,kind,result]+=1
        print(path,len(rows),'forward records')
    for key,num in sorted(summary.items()):print(*key,num)
    assert inspect(2520,qualified=True)=='COMPATIBLE_ONLY'
    assert inspect(2521,qualified=True)=='OUTSIDE_NOMINAL'
    assert inspect(2521)=='INVALID'
    assert inspect(2521,qualified=True,clipped=True)=='RANGE_FAULT'
if __name__=='__main__':
    if not __debug__:raise ValueError('Keep assertions enabled')
    limits()
    replay()

"""Check additional geometries, state-cap logic, physical alias and power constants."""
from bands import *
import itertools
def stress():
    rows=list(csv.DictReader(open(HERE.parent/'volume'/'extensions.csv')))
    rows+=list(csv.DictReader(open(HERE.parent/'volume'/'film.csv')))
    assert len(rows)==32
    passes=0
    for r in rows:
        k=Q('3.132') if r['test']=='W' else (Q(3) if r['test']=='print' else Q('8.7'))
        pen=PENALTY if r['test']=='W' else 0
        a=float(r['loaded']);j=int(r['code'])
        l,h=disk(k,j,pen)
        assert l<=float(r['open'])<=h
        for db in (40,45,50,55,60):
            D=compile_rule(k,db,p=PENALTY if r['test']=='W' else 0)
            for s in (-1,1):
                y=np.array([round(100*(a*(1+s*.001)*(1+s*10**(-db/20))+s*.095))],np.int64)
                verdict,ids=D(y,contract=True,guard_pass=True)
                assert verdict=='UNIQUE' and ids.tolist()==[j]
                passes+=1
    print(passes,'loaded extension tests passed')
def tetra():
    rows=list(csv.DictReader(open(HERE.parent/'volume'/'p1.csv')))
    assert len(rows)==16
    count=0
    for row in rows:
        k=Q(row['k'])
        def val(w):return complex(float(row[w+'_re']),float(row[w+'_im']))
        a=val('loaded')
        j=int(row['label'])
        l,h=disk(k,j)
        assert abs(val('open')-float(l+h)/2) <= float(h-l)/2
        assert abs(val('compliance')) < 2251 and float(row['residual'])<2e-10
        for db in (40,45,50,55,60):
            D=compile_rule(k,db)
            for s in (-1,1):
                t=a+s*.001*abs(a)
                y=np.array([round(100*(t.real+s*(abs(t)*10**(-db/20)+.095)))],np.int64)
                verdict,ids=D(y,contract=True,guard_pass=True)
                assert verdict=='UNIQUE' and ids.tolist()==[j]
                count+=1
    print(count,'tetrahedral signed tests passed')
def sharp():
    k=Q('8.7')
    # Four windows on H=40, final two codes. High input, full pads and z=1.
    for code in [14,15]:
        r=38+2/k+12*code
        assert Q('1.05')*r+Q('6.496')/k+Q(16,3)<250
        upper_lo=Q('.95')*r+BASIC[1]/k
        lower_hi=(Q('1.05')*r-BASIC[0]/k)/(1+Q(250,10**5))
        assert upper_lo<212<lower_hi
        print('four windows',code,float(upper_lo),'< 212 <',float(lower_hi))
    for L in [1,2,3,4]:
        b=8*L+6+2/k
        eta=12/(2*b+12*(2**(L+1)-3))
        print('ideal series threshold',L,str(eta),float(eta))
    # 1 unit side landing with a 90-degree affine turn in a uniform unit cube.
    # At most 24 units * 7.35 resistance + two end corrections and one z.
    r=Q('7.35')*(24+2*Q(4,9)*Q(29,3)*2+2) + 100*Q(32,3)
    assert r<2250
    print('loose guard arm bound',float(r))
    # For a severe loss of conductivity, bounds H and A up to 100.
    # H >=70, A<=100; high input gate, check lower reading vs last legal upper.
    for db in (40,50,60):
        eps=ppb(db); top=Q(int(enclose(k,db)[-1,1]),100)
        l=70-BASIC[0]/k; u=100+BASIC[1]/k
        low=l-(l+u)/2*Q(2250,102250)-(ALPHA+(1+ALPHA)*eps)*u-FIXED
        assert low>top
        print('physical outside test',db,float(low),'>',float(top))
        low_H=Q('27.2') if db==40 else Q('26.3')
        l=low_H-BASIC[0]/k
        exclude=l-(l+u)/2*Q(2250,102250)-(ALPHA+(1+ALPHA)*eps)*u-FIXED
        nominal=Q(int(enclose(k,db)[0,1]),100)
        assert exclude>nominal
        print('outside nominal if H>=',float(low_H),'at',db,'dB',float(exclude),'>',float(nominal))
def consistency():
    # Every possible set of survivors at one site and both sides of every threshold.
    count=0
    for db in (40,50):
        b=enclose(1,db)
        y={int(v+d) for v in b.ravel() for d in (-1,0,1)}
        sets={}
        for v in y:sets[tuple(np.flatnonzero((b[:,0]<=v)&(v<=b[:,1])))]=v
        D=compile_rule(1,db)
        for group in itertools.product(sets,repeat=3):
            a=np.array([sets[g] for g in group],np.int64)
            for limit in range(4):
                ans,z=D(a,guard_pass=True,contract=True,limit=limit)
                poss=[xs for xs in itertools.product(*group) if np.count_nonzero(xs)<=limit]
                assert ans==('REJECT' if not poss else 'UNIQUE' if len(poss)==1 else 'AMBIGUOUS')
                if ans=='UNIQUE':assert tuple(z)==poss[0]
                count+=1
    print('checked',count,'logical patterns against enumeration')
if __name__=='__main__':
    if not __debug__: raise ValueError('Enable assertions')
    stress(); tetra(); sharp(); consistency()

"""In-phase scalar compatibility check and deterministic adversarial replay."""
import math,csv,json
from pathlib import Path
from fractions import Fraction as Q
B=Path(__file__).resolve().parent
def classify(milliohm,db,*,model=False,hardware=False):
    if model is not True or hardware is not True or type(milliohm)!=int or type(db)!=int:
        return 'ABSTAIN'
    if db not in [40,45,50,55,60] or abs(milliohm)>2_048_000:
        return 'ABSTAIN'
    # Closed outer interval of an intact model. Outward integer ppm.
    ppm={40:10000,45:5624,50:3163,55:1779,60:1000}[db]
    lo=47058*(10**6-ppm)-50*10**6
    hi=57859*(10**6+ppm)+50*10**6
    if milliohm*10**6<lo or milliohm*10**6>hi:
        return 'OUTSIDE_INTACT_ENVELOPE'
    return 'COMPATIBLE_ONLY'

def main():
    if not __debug__:raise RuntimeError('checks required')
    cert=json.loads((B/'certificate.json').read_text())
    l,h=cert['healthy']
    assert l>47.058 and h<57.859
    assert classify(0,50)=='ABSTAIN'
    assert classify(0,50,model=True)=='ABSTAIN'
    with (B/'volume.csv').open() as f:rows=list(csv.DictReader(f))
    scores=[]
    for row in rows:
        name=row['name']
        t,u=map(float,[row['transfer_real'],row['loaded_real']])
        assert abs(u-t)<.030
        if name in ('intact','reference','quiet'):
            assert l<t<h
        elif name=='stripe':assert t>59.367
        elif name=='square':assert t>60.474
        elif name in ('edge','patchy'):assert t>58.215
        elif name=='split':assert t>60.672
        if name in ('reference','twin8'):
            assert abs(float(row['matched'])-54.5)<1e-10
        for db in [40,45,50,55,60]:
            for direction in [-1,1]:
                # Outward relative error, 0.015 ohm extra residual, 20-bit rounding,
                # then nearest milliohm for the integer decoder.
                y=u+direction*(10**(-db/20)*abs(t)+.015)
                voltage_code=round(y*256)
                assert -524288<=voltage_code<=524287
                adc=round(Q(1000*voltage_code,256))
                assert abs(adc*1e-3-t)<=10**(-db/20)*abs(t)+.05
                outcome=classify(adc,db,model=True,hardware=True)
                if name in ('intact','reference','quiet'):assert outcome=='COMPATIBLE_ONLY'
                if name in ('stripe','square','split','interior','edge','patchy','mixed'):assert outcome=='OUTSIDE_INTACT_ENVELOPE'
                scores.append(dict(name=name,n=row['n'],db=db,direction=direction,milliohm=adc,result=outcome))
    with (B/'replay.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=scores[0]);w.writeheader();w.writerows(scores)
    print(len(rows),'3D solves;',len(scores),'noisy records.')
    for name in dict.fromkeys(row['name'] for row in rows):
        q=[a['result'] for a in scores if a['name']==name]
        print(name,len(q),q.count('OUTSIDE_INTACT_ENVELOPE'),q.count('COMPATIBLE_ONLY'))
if __name__=='__main__':main()

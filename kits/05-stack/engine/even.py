"""Independent all-direction audit for the centered rectangle via mode (2,0)."""
from mode_audit import *
from readout import patch
def verify():
    ctx.prec=160
    tab=json.loads((ROOT/'physics/patch.json').read_text())['(2, 0)']
    shots={}
    with open(ROOT/'transport/nulls.csv') as f:
        for r in csv.DictReader(f):
            assert r['area_fraction']=='0.08' and decimal(r['peak11'])<decimal('1e-9')
            shots.setdefault((int(r['n']),int(r['leaf'])),[]).append(
                tuple(acb(decimal(r[p+'r']),decimal(r[p+'i'])) for p in 'LR'))
    assert len(shots)==12
    false=[];true=[]
    for (_,leaf),pairs in shots.items():
        assert len(pairs)==2
        assert max(abs(x).lower() for p in pairs for x in p)>decimal('.08')
        for j,((a,b,u),(c,d,v)) in enumerate(tab):
            A,B=acb(a,b),acb(c,d)
            D=abs(A)+abs(B)+u+v
            assert (u+v+30000)/D<decimal('.1')
            scores=[(abs(A*l-B*r)-u*abs(l)-v*abs(r))/D for l,r in pairs]
            if 1+j==leaf:true.append(max(z.upper() for z in scores))
            else:false.append(max(z.lower() for z in scores))
    print('min false',min(false),'max true',max(true))
    assert max(true)<decimal('-.000001')
    assert min(false)>decimal('.0280348')
    for db,e in NOISE_PPM.items():
        for (_,leaf),pairs in shots.items():
            y=tuple(tuple((round(float(z.real)*S),round(float(z.imag)*S)) for z in pair) for pair in pairs)
            assert patch(y,mode='20',db=db,qualified=True,closed=True)==('UNIQUE',(1<<(leaf-1),))
        if db>=45:assert all(z>arb(2*e+10001)/S for z in false)
        print(db, sum(z>arb(2*e+10001)/S for z in false),'/36 false-depth vetoes')
if __name__=='__main__':verify()

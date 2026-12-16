"""Ball proof on the archived decimal readings. No separate certification of PDE convergence."""
from mode_audit import ROOT, arb, acb, ctx, decimal, json, csv, S
def check():
    if not __debug__:raise RuntimeError()
    ctx.prec=160
    with (ROOT/'physics/tables.json').open() as f:t=json.load(f)
    gaps=[];nhi=nlo=0
    for name in ['three_350000','profiles_350000','air_12000','heat']:
        with (ROOT/'transport'/(name+'.csv')).open() as f:
            for r in csv.DictReader(f):
                m=int(r['mask'])
                if r['hz']=='12000':
                    if name=='air_12000' and r['tx']!='L':continue
                    k='left' if name=='heat' else 'ratio'
                    z=acb(decimal(r[k+'_re']),decimal(r[k+'_im']))
                    assert abs(z)<decimal('2.48')
                    l,h=('-2.477','-1.452') if m==11 else ('-1.210','-.560')
                    assert decimal(l)<z.real<decimal(h)
                    nlo+=1
                    continue
                if r.get('scenario','facial')!='facial':continue
                a=t['3' if name=='three_350000' else '4']['high'][m]
                for k,(x,y,b) in zip(('left','right'),a):
                    z=acb(decimal(r[k+'_re']),decimal(r[k+'_im']))
                    d=arb(b+22500)/S-abs(z-acb(x,y)/S)
                    assert d>arb(1)/S
                    gaps.append(d.lower())
                nhi+=1
    assert (nhi,nlo)==(872,214)
    print('PASS',nhi,'two-face records and',nlo,'slow ratios. Min slack after aperture, before .016 + noise:',min(gaps))
if __name__=='__main__':check()

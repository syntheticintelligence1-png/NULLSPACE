"""Consistency checks of CSV exports against their parameter estimates."""
import math
import csv
from pathlib import Path


FILES={
    'trials':(192,['case','sd','method']),
    'pair_trials':(48,['case','sd']),
    'generic':(48,['case','sd']),
    'stress':(128,['case','method','perturbation','amount']),
    'mobile':(32,['case','model','sd']),
    'twelve':(32,['case','layout','truth'])
}


def audit():
    for path in sorted(Path('.').glob('*.py')):
        compile(path.read_text(),str(path),'exec')
    messages=['Python syntax checked. CSV bookkeeping audit, no refitting.']
    total=0
    for tag,(count,keys) in FILES.items():
        with open(tag+'.csv',newline='') as f:
            rows=list(csv.DictReader(f))
        assert len(rows)==count
        assert len({tuple(row[key] for key in keys) for row in rows})==count
        for r in rows:
            assert None not in r and None not in r.values()
            def v(a):return float(r[a])
            def err(k):return v(k)-v(k+'_fit')
            def verify(k,e): assert math.isclose(v(k),e,rel_tol=1.e-11,abs_tol=1.e-13),(tag,k,v(k),e)
            suffix=['0','1'] if tag in ('pair_trials','generic') else ['']
            ok=True
            for n in suffix:
                xe=math.sqrt(sum(err(t+n)**2 for t in 'xyd'))/v('R'+n)
                re=abs(err('R'+n))/v('R'+n)
                ke=abs(err('kappa'+n))/v('kappa'+n)
                side=int((v('kappa'+n)-1)*(v('kappa'+n+'_fit')-1)>0.)
                passed=side and xe<=.1 and re<=.1 and ke<=.2
                for field,value in [('center_over_R',xe),('rel_R',re),('rel_kappa',ke),
                                    ('sign',side),('success',int(passed))]:
                    verify(field+n,value)
                ok=ok and passed
            verify('success',int(ok))
            if tag in ('mobile','twelve'):
                movable=[k[2:] for k in r if k.startswith('dx') and not k.endswith('_fit') and r[k]]
                assert len(movable)==(18 if tag=='mobile' else 10)
                assert all(math.isclose(math.hypot(v('dx'+j),v('dy'+j)),.001) for j in movable)
                verify('max_pad_error',max(math.hypot(err('dx'+j),err('dy'+j)) for j in movable))
                if r['rank']:
                    verify('rank',62 if tag=='mobile' else 38)
                    verify('cond',v('s_max')/v('s_min'))
        messages.append('%s.csv  %d distinct fits  %d pass  %d fail'%(tag,count,
                       sum(int(r['success']) for r in rows),sum(1-int(r['success']) for r in rows)))
        total+=len(rows)
    messages.append('All %d rows agree with the recorded sphere estimates and thresholds.'%total)
    messages.append('Position errors and condition-number ratios agree where reported.')
    return '\n'.join(messages)+'\n'


if __name__=='__main__':
    msg=audit()
    Path('audit.txt').write_text(msg)
    print(msg)

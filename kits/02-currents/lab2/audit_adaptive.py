"""Audit all adaptive CSV exports and design constraints."""
import csv,math
from pathlib import Path


def check():
    lines=['Static adaptive CSV checks, no refitting.']
    for name,n in [('correction',14),('mismatch',28),('optimized',72)]:
        with open(name+'.csv',newline='') as fp:
            records=list(csv.DictReader(fp))
        assert len(records)==n
        unique=set();maxea=0.;maxep=0.
        for r in records:
            combo=tuple(r.get(k) for k in ['regime','level','noise_sd','seed','method'])
            assert combo not in unique
            unique.add(combo)
            for phase,field in [('pilot','pilot_error'),('fit','corrected_error')]:
                err=math.sqrt(sum((float(r[x])-float(r[x+'_'+phase]))**2 for x in ['x','y','d','R','kappa','b']))
                assert math.isclose(err,float(r[field]),abs_tol=1.e-14)
            assert len(set(r['pairs'].split()))==6 and float(r['min_current'])>0
            if r.get('method')=='optimized':assert float(r['min_current'])>=.0015
            maxea=max(maxea,float(r['active_resid']))
            maxep=max(maxep,float(r['passive_resid']))
        lines.append('%s.csv  %d distinct rows. Max residual active %.4g, passive %.4g.'%(name,n,maxea,maxep))
    lines.append('All 114 pilot and corrected error pairs agree with reported estimates.')
    lines.append('All rows list six distinct passive pairs and positive minimum active current.')
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    result=check()
    Path('audit_adaptive.txt').write_text(result)
    print(result)

"""Run arithmetic and scan checks in a private temporary copy. Does not fetch anything."""
from pathlib import Path
import csv, hashlib, os, shutil, subprocess, sys, tempfile
from collections import Counter
ROOT=Path(__file__).resolve().parent
def records(p):
    with p.open() as f:return list(csv.DictReader(f))
def check_files():
    manifest=ROOT/'SHA256SUMS'
    if manifest.exists():
        names=manifest.read_text().splitlines()
        for item in names:
            h,p=item.split('  ',1)
            assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h,p
        print('PASS checksums',len(names))
def main():
    if not __debug__:raise ValueError('Use ordinary Python with assertions enabled')
    check_files()
    with tempfile.TemporaryDirectory() as tmp:
        temp=Path(tmp)
        for d in ('endbound','engine','battery','volume','materials'):
            shutil.copytree(ROOT/d,temp/d)
        shutil.copy(ROOT/'demo.py',temp/'demo.py')
        env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
        for step in ['endbound/verify.py','materials/budgets.py','volume/constants.py','volume/check.py',
                     'engine/bands.py','engine/audit.py','engine/replay.py','engine/fixture.py','engine/bottleneck.py',
                     'battery/certificate.py','battery/crosscheck.py','battery/replay.py','demo.py']:
            path=temp/step
            r=subprocess.run([sys.executable,'-B',path.name],cwd=path.parent,env=env,
                             capture_output=True,text=True)
            if r.returncode:
                print(r.stdout,r.stderr)
                raise RuntimeError(step)
            print('PASS',step,flush=True)
        y=records(temp/'engine/trials.csv')
        assert len(y)==30000
        model=[r for r in y if r['kind']=='model']
        assert len(model)==28200 and all(r['status']=='UNIQUE' and r['assigned']==r['truth'] for r in model)
        assert sum(r['truth']=='3' and r['single_mode']=='REJECT' for r in model)==7050
        aliases=[r for r in y if r['kind']=='cancel' and r['db']=='50']
        assert len(aliases)==30 and all(r['assigned']=='0' for r in aliases)
        for f in ('engine/bands.json','engine/totals.json','engine/trials.csv','battery/replay.csv'):
            assert (temp/f).read_text()==(ROOT/f).read_text(),f
        print('PASS all archived classifications, including forced model aliases')
    pin=records(ROOT/'layout/pins.csv')
    assert len(pin)==256 and sorted(int(r['pin_id']) for r in pin)==list(range(256))
    a=records(ROOT/'layout/placement.csv')
    assert Counter(int(r['code']) for r in a)=={0:16,1:16,2:16,3:16}
    for j,r in enumerate(records(ROOT/'layout/guard.csv')):
        assert int(r['rail'])==j==sum(int(r['phase_'+str(b)])<<b for b in range(6))
    print('PASS pin, placement and guard maps. Run Lean and CAD rebuilds separately.')
if __name__=='__main__':main()

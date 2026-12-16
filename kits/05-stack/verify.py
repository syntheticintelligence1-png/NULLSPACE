"""Execute certificate and data checks in a fresh temporary copy."""
import argparse, os, json, sys, shutil, subprocess, tempfile, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
def main():
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true',help='regenerate all finite-volume fields in a scratch directory')
    parser.add_argument('--lean',action='store_true',help='invoke formal/check.py with preinstalled Lean, Mathlib and LEAN_PATH')
    args=parser.parse_args()
    manifest=root/'SHA256SUMS'
    if manifest.is_file():
        for row in manifest.read_text().splitlines():
            digest,name=row.split('  ',1)
            assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
        print("Verified archive hashes",flush=True)
    with tempfile.TemporaryDirectory() as place:
        site=Path(place)/'work'
        shutil.copytree(root,site,ignore=shutil.ignore_patterns('__pycache__','.lake','.git'))
        env=os.environ.copy()
        env.pop("PYTHONOPTIMIZE",None)
        for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):env[k]='1'
        def run(s):
            print('RUN',s,flush=True)
            subprocess.run([sys.executable,'-B',Path(s).name],check=True,cwd=(site/s).parent,env=env)
        files=['physics/tables.json','physics/patch.json','count/verified.json','count/masks.csv']
        for s in ['physics/certify.py','physics/thermal.py','physics/patch.py','count/caliper.py']:run(s)
        if args.full:
            for s in ('run','three','airprobe','heat','modes'):run('transport/'+s+'.py')
            for p in sorted((site/'transport').glob('*.csv')):
                if p.name=='nulls.csv':continue
                print(p.name,'byte identical to original',p.read_bytes()==(root/'transport'/p.name).read_bytes(),flush=True)
        else:files+=['engine/patch.csv','engine/signed.csv']
        for s in ['transport/direct.py','transport/nulls.py','engine/replay.py','engine/audit.py','engine/mode_audit.py','engine/planar_audit.py','engine/even.py']:run(s)
        d=json.loads((site/'transport/check_350000.json').read_text())
        assert len(d)==6 and max(r['max_delta'] for r in d)<1e-9
        files+=['engine/summary.json','engine/integration.json']
        for s in files:
            assert (root/s).read_bytes()==(site/s).read_bytes(),s
        if args.lean:run('formal/check.py')
        print('PASS: certificate tables, count, independent checks, replays and modal audits')
if __name__=='__main__':main()

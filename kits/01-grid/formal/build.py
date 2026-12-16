"""Rebuild every local Lean module, then check their joint import.

Run lake env python3 build.py from this directory. A local standalone
mathlib environment can instead set LEAN_PATH before invocation.
"""
from pathlib import Path
import subprocess,os,re,sys,shutil,concurrent.futures as cf
os.chdir(Path(__file__).resolve().parent)
src=sorted(Path('.').glob('*.lean'))
deps={f.stem:set(re.findall(r'^import ([a-zA-Z0-9_]+)$',f.read_text(),re.M)) for f in src}
for f in src:
    txt=f.read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',txt):
        raise RuntimeError(f"Review forbidden declaration, tactic or placeholder in {f}")
    if deps[f.stem]-deps.keys():raise RuntimeError((f,deps[f.stem]-deps.keys()))
out=Path('_checked')
if out.exists():shutil.rmtree(out)
out.mkdir()
env=os.environ.copy()
env['LEAN_PATH']=str(out.resolve())+os.pathsep+env.get('LEAN_PATH','')
env['LEAN_NUM_THREADS']='2'
def run(mod):
    r=subprocess.run(['lean','-o',str(out/(mod+'.olean')),mod+'.lean'],
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
    return mod,r.returncode,r.stdout
version=subprocess.check_output(['lean','--version'],text=True).strip()
print(version,flush=True)
assert '4.19.0' in version
done=set()
with cf.ThreadPoolExecutor(max_workers=int(os.getenv('JOBS','3'))) as pool:
    while len(done)<len(src):
        batch=sorted(m for m in deps.keys()-done if deps[m]<=done)
        if not batch:raise RuntimeError('Cyclic imports')
        for m,rc,output in pool.map(run,batch):
            print('MODULE',m,flush=True)
            print(output,end='',flush=True)
            if rc or 'sorryAx' in output or 'error:' in output:sys.exit(1)
            done.add(m)
joint=''.join('import '+k+'\n' for k in sorted(done))
joint+='#print axioms Blind.universal_pairs\n#print axioms Blind.complete_order\n#print axioms Blind.ambiguous\n#print axioms Blind.rim_unique\n#print axioms Grid.twoStable\n#print axioms Grid.Power.threePowers\n#print axioms Grid.transferCeiling\n'
for name in ['Blind.fraction_barrier','Blind.sparse_scaled','Grid.Single.signed_scalar','Grid.Single.scalar_ceiling','Grid.twoTransferOrder','Grid.robust','Grid.Offset.robust_drift','Grid.Offset.fourth','Grid.Offset.twoDrift','Grid.Offset.twoDriftCeiling','Grid.Power.onePowerImpossible','Grid.Power.twoPowers','Grid.Contact.contact_signals','Grid.Contact.family_correct','Grid.Carrier.harmonic','Grid.Carrier.horizontal','Grid.Mode.concrete','Grid.Barrier.separation','Grid.Barrier.noisy_decode']:
    joint+=f'#print axioms {name}\n'
p=out/'Together.lean'
p.write_text(joint)
print('JOINT IMPORT',flush=True)
jointlog=subprocess.check_output(['lean',str(p)],text=True,env=env)
print(jointlog,end='')
for group in re.findall(r'depends on axioms: \[(.*?)\]',jointlog,re.S):
    if not set(x.strip() for x in group.split(',')) <= {'propext','Classical.choice','Quot.sound'}:
        raise RuntimeError(group)
if 'sorryAx' in jointlog:raise RuntimeError('Unexpected axiom')
print('PASS',len(done),'modules plus joint import',flush=True)

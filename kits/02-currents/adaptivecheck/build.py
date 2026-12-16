"""Compile the standalone modules, then recheck their public theorem dependencies."""
from pathlib import Path
import os,subprocess,re,tempfile
os.chdir(Path(__file__).parent)
if not __debug__: raise RuntimeError("Assertions must be active")
version = subprocess.check_output(["lean","--version"],text=True)
print(version.strip(),flush=True)
assert "4.19.0" in version
names = ["Gain", "Transcript", "AlgebraicFit"]
assert {p.stem for p in Path(".").glob("*.lean")}==set(names)
with tempfile.TemporaryDirectory(dir=".") as folder:
    root = Path(folder)
    env = os.environ.copy()
    env["LEAN_PATH"]=str(root.resolve())+os.pathsep+env.get("LEAN_PATH","")
    env["LEAN_NUM_THREADS"]="2"
    joint = ["import "+n for n in names]
    claims = []
    for n in names:
        path=Path(n+".lean")
        src=path.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",src)
        claims.extend(re.findall(r'^#print axioms .+$',src,re.M))
        print("Checking",path,flush=True)
        subprocess.run(["lean","-o",str(root/(n+".olean")),str(path)],env=env,check=True)
    p=root/"Together.lean"
    p.write_text("\n".join(joint+claims)+"\n")
    report=subprocess.check_output(["lean",str(p)],env=env,text=True)
    print("Joint import")
    print(report)
    sets=re.findall(r"depends on axioms: \[(.*?)\]",report,re.S)
    assert len(sets)+report.count("does not depend on any axioms")==len(claims)
    for s in sets:
        assert set(t.strip() for t in s.split(",")) <= {"propext","Classical.choice","Quot.sound"}
    print("PASS",len(names),"modules and",len(claims),"axiom checks")

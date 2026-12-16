"""Recompile and inspect theorem dependencies. Run via lake env python3 check.py."""
import subprocess
import pathlib
import re
import os
import sys
import tempfile

os.chdir(pathlib.Path(__file__).resolve().parent)
modules = ["Interval","Completeness","Examples"]
if "--core" not in sys.argv[1:]:
    modules.extend(["Fields","Polarization","Instrument","Receiver","Production","Guard","Limits","Bottleneck"])
version = subprocess.check_output(["lean", "--version"], text=True)
print(version.strip(), flush=True)
if "version 4.19.0," not in version:
    raise RuntimeError("Expected Lean 4.19.0")
with tempfile.TemporaryDirectory(dir=".") as td:
    root = pathlib.Path(td).resolve()
    env = dict(os.environ)
    env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    names = []
    for m in modules:
        f = pathlib.Path(m+".lean")
        src = f.read_text()
        if re.search(r'\b(admit|axiom|native_decide|sorry|unsafe)\b',src):
            raise RuntimeError("Disallowed declaration or placeholder in " + m)
        names.extend(re.findall(r"^theorem (\w+)", src, re.M))
        subprocess.run(["lean", "-DwarningAsError=true", "-o", str(root/(m+".olean")), str(f)],
                       env=env, check=True)
        print("Compiled", f, flush=True)
    checks = ["import "+m for m in modules]
    checks += ["#print axioms Industrial."+n for n in names]
    path = root/"Check.lean"
    path.write_text("\n".join(checks)+"\n")
    log = subprocess.check_output(["lean", str(path)], env=env, text=True)
    print(log, end="")
    for n in names:
        m = re.search(r"'Industrial\."+n+r"' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", log,re.S)
        if not m: raise RuntimeError("Missing check: "+n)
        used = {z.strip() for z in m[1].split(",")} if m[1] else set()
        if used - {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError(f"{n}: unexpected dependencies {used}")
    print("PASS",len(names),"theorem dependency checks")

"""Recompile and inspect theorem dependencies. Run via lake env python3 check.py."""
import subprocess
import pathlib
import re
import os
import sys
import tempfile

os.chdir(pathlib.Path(__file__).resolve().parent)
modules = ["Decision"] if "--core" in sys.argv[1:] else ["Decision", "Spectral", "Bridge", "Strips", "Perturbation", "Oracle", "Collision"]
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
    checks += ["#print axioms Triage."+n for n in names]
    path = root/"Check.lean"
    path.write_text("\n".join(checks)+"\n")
    log = subprocess.check_output(["lean", str(path)], env=env, text=True)
    print(log, end="")
    for n in names:
        m = re.search(r"'Triage\."+n+r"' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", log,re.S)
        if not m: raise RuntimeError("Missing check: "+n)
        used = {z.strip() for z in m[1].split(",")} if m[1] else set()
        if used - {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError(f"{n}: unexpected dependencies {used}")
    print("PASS",len(names),"theorem dependency checks")
    sample = pathlib.Path("example.txt").read_text()
    cases = [
        ("two H", sample, "BOX_H 2"),
        ("ambiguity", "4"+sample[1:], "INDETERMINATE 3"),
        ("out of bounds", sample.replace("110", "180"), "INDETERMINATE 0"),
        ("other only", sample.replace("110", "0"), "INDETERMINATE 1"),
        ("I", sample.replace("110", "115"), "BOX_I 1"),
        ("corrupt", sample.replace("110", "NaN"), "INDETERMINATE invalid-input"),
        ("negative radius", sample.replace("109 0","109 -1"), "INDETERMINATE invalid-input"),
        ("wrong dimension", sample.replace("110 -23", "110"), "INDETERMINATE invalid-input"),
        ("big int", "1\n1000000000000000000000000000\nI 0 1 0 1 0 1 999999999999999999999999999 0\n","BOX_I 1"),
    ]
    for name, data, expected in cases:
        p = root/"sample.txt"
        p.write_text(data)
        result = subprocess.check_output(["lean","--run","Run.lean",str(p)], env=env, text=True)
        if result.splitlines()[0] != expected:
            raise RuntimeError(f"{name}: got {result!r}, expected {expected!r}")
        print("PASS",name,expected)

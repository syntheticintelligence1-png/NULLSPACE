"""Check the Lean module and run the exact rational examples."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

os.chdir(Path(__file__).resolve().parent)
version = subprocess.check_output(["lean", "--version"], text=True)
print(version.strip(), flush=True)
if "4.19.0" not in version:
    raise RuntimeError("Use Lean v4.19.0 with mathlib v4.19.0")
source = Path("Confluent.lean").read_text()
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source):
    raise RuntimeError("Unexpected proof shortcut")
claims = re.findall(r"^#print axioms .+$", source, re.M)
if len(claims) != 6:
    raise RuntimeError("Expected six public theorem checks")
with TemporaryDirectory(dir=".") as folder:
    root = Path(folder).resolve()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    subprocess.run(["lean", "-o", str(root / "Confluent.olean"), "Confluent.lean"],
                   check=True, env=env, stdout=subprocess.DEVNULL)
    script = root / "Import.lean"
    script.write_text("import Confluent\n" + "\n".join(claims) + "\n")
    report = subprocess.check_output(["lean", str(script)], text=True, env=env)
    print(report, end="", flush=True)
    rows = re.findall(r"depends on axioms: \[(.*?)\]", report, re.S)
    if len(rows) != len(claims):
        raise RuntimeError("Missing theorem output")
    for row in rows:
        if not {item.strip() for item in row.split(",")} <= {
                "propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Unexpected axiom {row}")
print("PASS compiled module with six reimported theorem checks", flush=True)
subprocess.run([sys.executable, "witness.py"], check=True)

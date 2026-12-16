"""Synthetic replay. No live scanner or patient input. Run with python -B demo.py."""
import os
import sys
from pathlib import Path
from time import perf_counter_ns
from hashlib import sha256

sys.dont_write_bytecode = True
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT / "sparse"), str(ROOT / "engine")]
import numpy as np
from verify import Protocol, certify_minimum, STACK, PPB
from replay import decode_nv, encode, norm

def integrity():
    entries = (ROOT / "SHA256SUMS").read_text().splitlines()
    for entry in entries:
        digest, item = entry.split("  ", 1)
        if sha256((ROOT/item).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"{item} changed. Run this demo on a fresh extraction.")
    print(f"Checked {len(entries)} archived files against the supplied hashes.")

def run_stack():
    A = dict(np.load(STACK / "atlas.npz"))
    outcomes = certify_minimum(A)
    print(f"Checked {outcomes['checked']:,} overlap witnesses for subsets of up to three drives.")
    sim = np.load(ROOT / "lift" / "offsets.npz")
    rng = np.random.default_rng(10649)
    for count in (4, 3):
        p = Protocol(A, count)
        decide = p.rule(p.db)
        assert p.C.threshold("rms") == {3:2893940, 4:3555472}[count]
        print(f"\n{p.db} dB | {p.endpoints} | {len(p.I)} passive values")
        # Label and location never enter the rule. Score after decoding.
        elapsed = []
        for j, v in enumerate(sim["features"]):
            x = v.real[p.I]
            u = rng.standard_normal(x.size)
            noisy = x + u * (10**(-p.db/20) * norm(x) / norm(u))
            y = np.rint(noisy * PPB).astype(np.int64)
            start = perf_counter_ns()
            ids = decide(y, contract=True)
            label, sites = p.C.verdict(ids)
            elapsed.append((perf_counter_ns()-start)/1e6)
            k = int(sim["ID"][j])
            assert ids == (k,) and label == A["label"][k]
            if j in (0,6,54,70):
                print(f"  row {j:2}   {label:7}  {sites or '-'}")
                assert not decide(y)  # disabled without a coverage assumption
        print(f"  {len(elapsed)} correct IDs on moved pads. Median decision {np.median(elapsed):.3f} ms.")

def run_head():
    db = np.load(ROOT / "truth" / "scans.npz")
    a, b = db["Y"][7:9]
    assert list(db["label"][7:9]) == ["H","I"]
    assert np.array_equal(db["z"][7], db["z"][8])
    # One and the same observation passes the two error budgets.
    eps = 0.001
    common = a + (b-a) * (norm(a)/(norm(a)+norm(b)))
    ratios = [norm(common-x)/norm(x) for x in (a,b)]
    assert max(ratios) < eps
    obs = encode(common)
    q = int(np.ceil(1e9 * eps * norm(common)/(1-eps)))+1
    assert decode_nv(obs,q) == ("INDETERMINATE",())
    label, rows = decode_nv(obs,q,contract=True)
    assert label == "INDETERMINATE" and len(rows)==7
    print("\nHead phantom | deep 10 mL | same drifting contacts | 60 dB passive budget")
    print(f"  One common record is within {max(ratios)*1e6:.2f} ppm of BOTH signals (limit 1000 ppm).")
    print(f"  {label} | {len(rows)} surviving rows. No diagnostic claim.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled.")
    print("Synthetic electrical tomography | research only")
    integrity()
    run_stack()
    run_head()

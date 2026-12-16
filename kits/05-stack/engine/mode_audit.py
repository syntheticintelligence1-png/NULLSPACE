"""All-direction audit of the archived (1,1) fields. Run with python-flint.

Run 'python engine/mode_audit.py' from the Wave directory. Only the CSV
decimals and integer coefficient disks are inputs. No solver or decoder is
imported. This certifies robustness about those stored numerical fields.
It gives no bound on continuum discretization error or actual probe bias.

For one shot z=(L,R), let D=|a|+|b|+u+v and
    F(z) = (|aL-bR| - u|L| - v|R|)/D.
The triangle inequality makes F 1-Lipschitz in max(|dL|,|dR|). At the
digitized point y, readout.match_patch certainly accepts F(y)<=E and
certainly rejects F(y)>E+rho. Indeed each of its four upward norm roundings
adds at most one grid step, so rho = step*(u+v+2E)/D suffices.
An arbitrary analog error E per complex channel followed by nearest I/Q
rounding moves z by at most E+delta. Thus F(z)+delta<=0 keeps the true
row on both shots. F(z)>2E+delta+rho excludes a false row on one shot.
The null test is exact on the digital grid since E/step is integral.
All inequalities use the largest E, hence apply to each smaller setting
with its own matching noise budget. Positive labels require both external
qualification and the closed single-plane family.
"""
import csv
import json
from fractions import Fraction
from pathlib import Path

from flint import acb, arb, ctx, fmpq

ROOT = Path(__file__).resolve().parents[1]
S = 10**6
NOISE_PPM = {40: 10000, 45: 5624, 50: 3163, 55: 1779, 60: 1000}


def decimal(s):
    f = Fraction(s)
    return arb(fmpq(f.numerator, f.denominator))


def fields():
    counts = {40: 10, 80: 10, 160: 3, 320: 1}
    data = {}
    with (ROOT / "transport/modes_350000.csv").open(newline="") as file:
        for r in csv.DictReader(file):
            if (r["i"], r["j"]) != ("1", "1"):
                continue
            n, variant, mask = map(int, (r["n"], r["variant"], r["mask"]))
            assert int(r["refine"])*40 == n and r["hz"] == "350000"
            key = n, variant, mask, r["tx"]
            assert key not in data
            data[key] = tuple(acb(decimal(r[p+"_re"]), decimal(r[p+"_im"]))
                              for p in ("left", "right"))
    assert set(data) == {(n, v, m, tx) for n, count in counts.items()
                         for v in range(count) for m in (0, 1, 2, 4, 8) for tx in "LR"}
    return data


def audit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ctx.prec = 160
    step = arb(1)/S
    E = (5000 + max(NOISE_PPM.values()))*step
    delta = arb(2).sqrt()*step/2
    table = json.loads((ROOT / "physics/patch.json").read_text())["(1, 1)"]
    assert len(table) == 4
    rows = {}
    for j, pair in enumerate(table):
        assert all(type(x) is int for side in pair for x in side)
        (a, b, u), (c, d, v) = pair
        assert min(u, v) >= 0
        A, B, U, V = acb(a, b)/S, acb(c, d)/S, arb(u)/S, arb(v)/S
        D = abs(A)+abs(B)+U+V
        assert D > 0
        rho = step*(U+V+2*E)/D
        assert rho < decimal("0.000000076")
        rows[1 << j] = A, B, U, V, D, rho

    data = fields()
    true, false, null = [], [], []
    for n, variant, mask, tx in sorted(data):
        if tx != "L":
            continue
        shots = [data[n, variant, mask, t] for t in "LR"]
        if mask == 0:
            # A digital perturbation <=E from zero matches all five labels
            # by the triangle inequality. Here rounding must fit inside E.
            assert all(z.is_zero() for pair in shots for z in pair)
            continue
        levels = [abs(z) for pair in shots for z in pair]
        assert all(h+E+delta < 2 for h in levels)  # I/Q range gate
        peak = max(h.lower() for h in levels)
        assert peak > 2*E+delta
        null.append(peak)
        for m, (A, B, U, V, D, rho) in rows.items():
            scores = [(abs(A*L-B*R)-U*abs(L)-V*abs(R))/D for L, R in shots]
            if m == mask:
                bound = max(x.upper() for x in scores)
                assert bound+delta < 0
                true.append(bound)
            else:
                bound = max(x.lower() for x in scores)
                assert bound > 2*E+delta+rho
                false.append(bound)
    assert len(true) == len(null) == 96 and len(false) == 288
    assert max(true) < decimal("-0.00103534")
    assert min(false) > decimal("0.03331946")
    print("PASS 96 twin cases, 288 wrong depths, 24 exact null controls")
    print("Worst true F, upper bound", max(true))
    print("Worst false depth, lower bound on best shot F", min(false))
    print("Minimum peak against null, lower bound", min(null))
    print("Worst cutoff with I/Q and norm rounding, upper bound",
          (2*E+delta+max(row[-1].upper() for row in rows.values())).upper())


if __name__ == "__main__":
    audit()

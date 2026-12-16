"""Direct circuit check for bounded contact-cancelling address channels.

Six current patterns suffice for both orientations. Each is normalized in L1.
The operator budget of an output is the sum, over drive patterns, of
||drive||_1 ||pickup||_1. The label is XF-YFt from new_contact.py.
The direct solve includes one arbitrary series electrode per rim vertex.
The decoder receives neither their resistances nor the grid conductance.
Run with Python, NumPy and SciPy in the same directory as new_contact.py.
"""

import os
import sys
sys.dont_write_bytecode = True
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
from new_contact import design as label_design, unit_resistances, phi

SEED = 29165520
SIZES = (4, 7, 12, 20, 31)
q = 3 - np.sqrt(8.)


def horizontal_formula(n, r, j):
    """Raw ideal H channels before multiplying by gain / (512 n^2)."""
    z = q**(2*n)
    l2, r2 = q**(2*r), q**(2*(n-r))
    a = 1 - (l2 + r2)/(1+z)
    b = r/n - (r2 - z*l2)/(1-z*z)
    return np.array([a, b, j*a/n])


def circuit_design(n):
    assert n >= 4
    m = n-1
    z = q**(2*n)
    rim, dx, dy, px, py = label_design(n)
    y, x = np.indices((n, n))
    x, y = x.astype(float), y.astype(float)
    interior = np.ones(n*n, dtype=bool)
    interior[rim] = False
    harmon = []

    def trace(f):
        return f.ravel()[rim]

    def load(f):
        # Unit-grid Laplacian, without any electrode/contact model.
        a = np.zeros_like(f)
        u, v = np.diff(f, axis=0), np.diff(f, axis=1)
        a[:-1] -= u
        a[1:] += u
        a[:, :-1] -= v
        a[:, 1:] += v
        harmon.append(np.abs(a.ravel()[interior]).max())
        return trace(a)

    def layers(s, t):
        return (q**(s+1)*(-1.)**t/(1-q), q**(n-s)*(-1.)**t/(1-q))

    l, r = layers(x, y)
    fields = (x, y, l, r, l.T, r.T)
    loads = np.array([load(f) for f in fields])
    norm = np.abs(loads).sum(axis=1)
    drives = loads / norm[:, None]
    assert np.allclose(drives[:2], [dx, dy], rtol=0, atol=1e-15)
    # Each row is a linear functional of electrode voltages for all drives.
    obs = np.zeros((7, 6, len(rim)))
    obs[0, 0], obs[0, 1] = px[0], py[0]
    for flip in (0, 1):
        X, Y = fields[flip], fields[1-flip]
        left, right = 2+2*flip, 3+2*flip
        fL, fR = fields[left], fields[right]
        K, W = (X**2+X-Y**2)/(2*n), X*Y/n
        specs = (
            (X, -fL/(1+z), -fR/(1+z)),
            (K, z*fL/(1-z*z), -fR/(1-z*z)),
            (W, -Y*fL/(n*(1+z)), -Y*fR/(n*(1+z))),
        )
        for ch, (Xpickup, Lpickup, Rpickup) in enumerate(specs):
            raw = np.zeros((6, len(rim)))
            raw[flip], raw[left], raw[right] = map(load, (Xpickup, Lpickup, Rpickup))
            # For LY != 0 set h so the contact product vanishes pointwise.
            contact = (raw*loads).sum(axis=0)
            h = raw[1-flip]
            ends = loads[1-flip] != 0
            h[ends] = -contact[ends]/loads[1-flip, ends]
            # Complete h on two current-free sites of the Y drive.
            # alpha + beta = -sum h, alpha + (m-1) beta = -remaining intact work.
            needed_mass = -h.sum()
            needed_moment = -(raw * np.array([trace(f) for f in fields])).sum()
            beta = (needed_moment - needed_mass)/(m-2)
            alpha = needed_mass - beta
            h[(trace(X) == 0) & (trace(Y) == 1)] = alpha
            h[(trace(X) == 0) & (trace(Y) == m-1)] = beta
            obs[1+3*flip+ch] = raw * norm[:, None] / (512*n*n)

    # Unit L1 drive normalization. Test each drive and each pickup separately
    # for balance, and each output jointly for its budget, intact and contact terms.
    electrode_traces = np.array([trace(f) for f in fields])/norm[:, None]
    budget = np.sum(np.abs(obs).sum(axis=2)*np.abs(drives).sum(axis=1), axis=1)
    metrics = np.array([max(harmon), np.abs(drives.sum(axis=1)).max(),
                        np.abs(obs.sum(axis=2)).max(),
                        np.abs((obs * drives).sum(axis=1)).max(),
                        np.abs((obs * electrode_traces).sum(axis=(1,2))).max()])
    assert metrics.max() < 1e-11, (n, metrics)
    assert np.abs(drives).sum(axis=1).max() <= 1+1e-12
    assert budget.max() <= 1+1e-12, (n, budget)
    return rim, drives, obs, budget, metrics


def decode(n, out):
    """Use only the four relevant signed outputs."""
    assert np.isfinite(out[0]) and out[0] != 0.
    o = "H" if out[0] < 0 else "V"
    A, B, C = out[1:4] if o == "H" else out[4:7]
    assert A > 0
    r, j = n*B/A, n*C/A
    return (o, int(np.rint(r))-1, int(np.rint(j))), r, j, A


def run(n, rng):
    rim, drives, obs, budget, invariants = circuit_design(n)
    N, nr = n*n, len(rim)
    index = {v: pos for pos, v in enumerate(rim)}
    keep = np.arange(N+nr) != (n//2)*n + n//2
    edges = [(o, i, j) for o in ("H", "V")
             for i in range(n-1) for j in range(n)]
    pairs = [(n*j+i, n*j+i+1) if o == "H"
             else (n*i+j, n*(i+1)+j) for o, i, j in edges]
    pairs += [(v, N+e) for e, v in enumerate(rim)]
    a, b = np.array(pairs).T
    t = np.arange(len(pairs))
    D = sparse.csr_matrix((np.r_[np.ones(len(t)), -np.ones(len(t))],
                          (np.r_[t, t], np.r_[a, b])),
                          shape=(len(pairs), N+nr))[:, keep]
    rhs = np.zeros((N+nr-1, 12))
    rhs[-nr:, ::2] = drives.T
    rhs[-nr:, 1::2] = -drives.T
    R = unit_resistances(n)
    worst = np.zeros(8)
    least = np.full(3, np.inf)
    full = 0
    # Check every combination of signs on the orientation output and
    # the three selected readings, at the inclusive absolute noise bound.
    from itertools import product
    signs = np.array(list(product((-1., 1.), repeat=4)))
    for e, target in enumerate(edges):
        loss = 1. if rng.random() < .25 else rng.uniform(.1, 1.)
        full += int(loss == 1.)
        c = 10.**rng.uniform(-.5, .5)
        contacts = 10.**rng.uniform(-2., 2., nr)
        offsets = rng.uniform(-.25, .25, (nr, 6))
        conductances = np.r_[np.full(len(edges), c), 1/contacts]
        conductances[e] *= 1-loss
        lap = (D.T @ D.multiply(conductances[:, None])).tocsc()
        sol = splu(lap).solve(rhs)
        residual = np.abs(lap @ sol - rhs).max()
        positive, negative = sol[-nr:, ::2] + offsets, sol[-nr:, 1::2] + offsets
        demod = (positive - negative)/2
        reversal = np.abs(demod-sol[-nr:, ::2]).max()
        out = (obs * demod.T).sum(axis=(1, 2))
        got, rr, jj, A = decode(n, out)
        if got != target:
            raise AssertionError((n, target, got, out, c, loss))
        o, i, j = got
        r = i+1
        selected = out[1:4] if o == "H" else out[4:7]

        # Use the actual trial loss/c only to choose the test radius.
        # The decoder itself receives n and the noisy readings.
        noise_radius = (loss/c)/(8192*n**3)
        selected_indices = [0,1,2,3] if o == "H" else [0,4,5,6]
        for perturb in signs:
            noisy = out.copy()
            noisy[selected_indices] += noise_radius * perturb
            if decode(n, noisy)[0] != target:
                raise AssertionError(("noisy decode failed", target, noisy))
        # Verify the analytic formulas separately after decoding.
        shape = horizontal_formula(n, r, j)
        gamma = loss/(c*(1-loss*R[i,j]))
        theory = gamma*shape/(512*n*n)
        label = (phi(n, 1, r, j, True) - phi(n, 1, i, j, True))/(8*n*n)
        expected_label = gamma * (label if o == "H" else -label)
        outputs_error = np.abs(selected-theory).max()
        label_error = abs(out[0]-expected_label)
        # Two spare electrodes on the unaffected drive give the common c.
        dv = (demod[index[2*n], 1] - demod[index[n], 1]) if o == "H" else (
              demod[index[2], 0] - demod[index[1], 0])
        c_est = 1/(2*n*dv)
        gain_est = c_est*A*(512*n*n)/shape[0]
        loss_est = gain_est/(1+gain_est*R[i,j])
        worst = np.maximum(worst, [abs(rr-r), abs(jj-j), outputs_error, label_error,
                                   abs(c_est/c-1), abs(loss_est-loss), reversal, residual])
        least = np.minimum(least, [shape[0], abs(label)*n**3,
                                   .5 - abs(n*shape[1]/shape[0]-r)])
    assert np.all(worst < [1/30, 1e-5, 1e-10, 1e-10, 1e-8, 1e-6, 1e-12, 1e-10]), worst
    assert np.all(least > [0.96, 1/100, 0.466]), least
    result = (n, len(edges), full, budget, invariants, worst, least)
    print(f"{n:2d} {len(edges):5d} {full:5d}   " + "  ".join(f"{v:.3e}" for v in worst), flush=True)
    return result


def main():
    print("Direct contact circuit. Six unit L1 drives, each with both polarities.")
    print("Sizes", SIZES, "seed", SEED)
    print("Log-uniform c in 10^[-0.5,0.5], independent r_i in 10^[-2,2].")
    print("Offsets uniform on [-0.25,0.25] and fixed between opposite polarities.")
    print("Loss is 1 with probability 1/4, uniform on [0.1,1) otherwise.")
    print("One draw per edge. All location and calibration inputs come from electrode voltages.")
    print("Max errors. The r column includes the analytic bias before rounding.")
    print(" n edges  full   r_error    j_error    ABC_abs    label_abs  c_relative loss_abs   reversal   KCL")
    rng = np.random.default_rng(SEED)
    results = [run(n, rng) for n in SIZES]
    print(" n  label_cost A_cost     B_cost     C_cost     min_A_raw  min_n^3|label|/gain  min_r_margin")
    for n, _, _, budget, _, _, least in results:
        assert np.allclose(budget[1:4], budget[4:], atol=1e-12, rtol=0)
        print(f"{n:2d}  " + "  ".join(f"{v:.3e}" for v in [*budget[:4], *least]))
    print("Max residuals for harmonicity, drive balance, pickup balance, contact coefficient, intact work")
    print("  ".join(f"{v:.3e}" for v in np.max([r[4] for r in results], axis=0)))
    print("All",16*sum(r[1] for r in results),"signed endpoint perturbations decoded at (loss/c)/(8192 n^3).")
    print("PASS:", sum(r[1] for r in results), "locations and losses including",
          sum(r[2] for r in results), "full breaks.")


if __name__ == "__main__":
    main()

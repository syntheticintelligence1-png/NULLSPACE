"""Direct numerical test of two boundary drives and three contact-free outputs.

Run with Python 3, NumPy and SciPy.  All random choices are reproducible.
Each fault is simulated by building the damaged grid with an extra electrode
node for every boundary vertex and an independent series resistor to each
electrode. The numerical forward solve does not use the rank-one update or
the analytic decoder. Reversing the applied current removes additive offsets
that stay fixed over each pair of opposite polarities.

The decoder is given just the size and three signed scalars. It knows neither
the common grid conductance c nor any electrode resistance. For n >= 4 an additional differential
readout on the unaffected drive recovers c. The loss estimate uses that
measured c (supplied c at n=3) and the intact unit-grid DCT formula. All tests here are floating-point checks.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu

SIZES = (3, 4, 7, 12, 20, 31)
SEED = 29165519


def psi(n, k, x):
    a = k * np.pi / n
    return np.cos(a * (x + 0.5)) / np.cos(a / 2)


def mu(n, k):
    return 2 * np.arcsinh(np.sin(np.pi * k / (2 * n)))


def envelope(n, k, d, even):
    a = mu(n, k)
    f, g = (np.cosh, np.sinh) if even else (np.sinh, np.cosh)
    return f(a * d) / (2 * g(a * n / 2) * np.sinh(a / 2))


def phi(n, k, x, y, even):
    return psi(n, k, x) * envelope(n, k, y - (n - 1) / 2, even)


def decode(n, outputs):
    """Return orientation, longitudinal index and depth. No nuisance inputs."""
    A, B, C = outputs
    if not (np.isfinite(A) and A != 0):
        raise ValueError("zero or nonfinite orientation signal")
    horizontal = A < 0
    r, s = (B / A, C / A) if horizontal else (-C / A, -B / A)
    a = mu(n, 1)
    middle = (n - 1) / 2
    depth = middle + np.arctanh(r / np.tanh(n * a / 2)) / a
    j = int(np.rint(depth))
    scale = (2 * np.tan(np.pi / n) / np.tan(np.pi / (2 * n))
             * envelope(n, 2, j - middle, True)
             / envelope(n, 1, j - middle, True))
    longitudinal = n / np.pi * np.arccos(s / scale) - 1
    i = int(np.rint(longitudinal))
    return ("H" if horizontal else "V", i, j), max(
        abs(depth - j), abs(longitudinal - i))


def unit_resistances(n):
    """Independent cosine expansion for a horizontal edge and its transpose."""
    j, k = np.arange(n)[:, None], np.arange(n)[None, :]
    Q = np.sqrt(2.0 / n) * np.cos(np.pi * (j + 0.5) * k / n)
    Q[:, 0] = 1 / np.sqrt(n)
    lam = 4 * np.sin(np.pi * k / (2 * n))**2
    denom = lam + lam.T
    denom[0, 0] = np.inf
    return np.diff(Q, axis=0)**2 @ (1 / denom) @ (Q**2).T


def design(n):
    m = n - 1
    y, x = np.indices((n, n))
    rim = np.flatnonzero((x == 0) | (x == m) | (y == 0) | (y == m))
    x, y = x.ravel()[rim], y.ravel()[rim]
    # Unit-grid LX/(2n), LY/(2n). Positive at right and bottom respectively.
    X = ((x == m).astype(float) - (x == 0)) / (2 * n)
    Y = ((y == m).astype(float) - (y == 0)) / (2 * n)

    def pickup(x, y, k, p):
        return psi(n, k, x) * ((y == m) + p * (y == 0)) / (4 * n)

    modes = ((1, 1), (1, -1), (2, 1))
    px = np.array([pickup(x, y, k, p) for k, p in modes])
    py = np.array([pickup(y, x, k, p) for k, p in modes])
    # Combined rows represent XF - YFt, XG + YHt, XH + YGt.
    py = np.vstack((-py[0], py[2], py[1]))
    assert np.abs(np.vstack((X, Y, px, py)).sum(axis=1)).max() < 1e-14
    assert np.abs(px * X + py * Y).max() < 1e-14
    assert np.abs(px @ x + py @ y).max() < 1e-13
    return rim, X, Y, px, py


def run(n, rng):
    rim, X, Y, px, py = design(n)
    N = n*n
    nr = len(rim)
    ground = (n//2)*n + n//2
    keep = np.arange(N + nr) != ground
    edges = [(o, i, j) for o in ("H", "V")
             for i in range(n-1) for j in range(n)]
    pairs = [(n*j + i, n*j + i + 1) if o == "H"
             else (n*i + j, n*(i+1) + j) for o, i, j in edges]
    pairs += [(v, N + e) for e, v in enumerate(rim)]
    a, b = np.array(pairs).T
    # Incidence matrix for the full circuit, including the series resistors.
    t = np.arange(len(pairs))
    D = sparse.csr_matrix((np.r_[np.ones(len(t)), -np.ones(len(t))],
                          (np.r_[t, t], np.r_[a, b])),
                          shape=(len(pairs), N + nr))[:, keep]
    # Both polarities for each drive. The last nr unknowns are electrodes.
    rhs = np.zeros((N + nr - 1, 4))
    rhs[-nr:] = np.column_stack((X, -X, Y, -Y))
    R = unit_resistances(n)
    full = 0
    worst = np.zeros(7)
    index = {v: pos for pos, v in enumerate(rim)}
    min_signal = np.inf
    for e, target in enumerate(edges):
        # One random loss per edge, with a positive probability of a full break.
        loss = 1.0 if rng.random() < 0.25 else rng.uniform(0.1, 1.0)
        full += int(loss == 1.0)
        c = 10.0**rng.uniform(-0.5, 0.5)
        contacts = 10.0**rng.uniform(-2, 2, nr)
        offsets = rng.uniform(-0.25, 0.25, (nr, 2))
        conductances = np.r_[np.full(len(edges), c), 1 / contacts]
        conductances[e] *= 1 - loss
        lap = (D.T @ D.multiply(conductances[:, None])).tocsc()
        lu = splu(lap)
        # Two direct solves, one for each drive, each with both signs.
        sol = np.column_stack((lu.solve(rhs[:, :2]), lu.solve(rhs[:, 2:])))
        residual = np.abs(lap @ sol - rhs).max()
        positive = sol[-nr:, ::2] + offsets
        negative = sol[-nr:, 1::2] + offsets
        demod = (positive - negative) / 2
        reversal_error = np.abs(demod - sol[-nr:, ::2]).max()
        obs = px @ demod[:, 0] + py @ demod[:, 1]
        recovered, coordinate_error = decode(n, obs)
        if recovered != target:
            raise AssertionError((n, target, recovered, obs, c, loss))

        # Independent checks only after the location is decoded.
        o, i, j = recovered
        f, g, h = [phi(n, k, i+1, j, even) - phi(n, k, i, j, even)
                   for k, even in ((1, True), (1, False), (2, True))]
        template = np.array((f, g, h) if o == "H" else (-f, h, g))
        gamma = loss / (c * (1 - loss * R[i, j]))
        expected = gamma * template / (8*n*n)
        abs_error = np.abs(obs - expected).max()
        scaled_error = abs_error / abs(expected[0])
        # On the unaffected drive the indicated electrodes carry zero current.
        # For n=3 only one internal level exists, so c is supplied for this
        # optional estimate. Neither c nor this readout is used by decode().
        if n >= 4:
            if o == "H":
                delta = demod[index[2*n], 1] - demod[index[n], 1]
            else:
                delta = demod[index[2], 0] - demod[index[1], 0]
            c_est = 1 / (2*n*delta)
        else:
            c_est = c
        scaled_gain = c_est * obs[0] * (8*n*n) / template[0]
        recovered_loss = scaled_gain / (1 + scaled_gain * R[i, j])
        min_signal = min(min_signal, abs(obs[0]))
        worst = np.maximum(worst, [coordinate_error, reversal_error, residual,
                                    abs_error, scaled_error, abs(c_est/c-1),
                                    abs(loss-recovered_loss)])
    limits = np.array([1e-4, 1e-12, 1e-10, 1e-10, 1e-5, 1e-8, 1e-5])
    if not np.all(worst < limits):
        raise AssertionError((n, worst, limits))
    errors = [f"{x:.3e}" for x in worst]
    if n == 3:
        errors[-2] = " supplied"
    print(f"{n:2d} {len(edges):5d} {full:5d} {min_signal:.3e}  "
          + "  ".join(errors), flush=True)
    return len(edges), full, worst


def main():
    rng = np.random.default_rng(SEED)
    print("Numerical contact-circuit checks. Seed", SEED)
    print("c log-uniform on [10^(-1/2),10^(1/2)], independent contact")
    print("resistances log-uniform on [0.01,100], offsets uniform on [-0.25,0.25].")
    print("Loss is 1 with probability 1/4, uniform on [0.1,1) otherwise.")
    print("Each edge is tested once. All nuisance values are redrawn per edge.")
    print("Errors are maxima. Scaled error is max output error / |nominal first output|.")
    print("The location decoder never uses c. Loss uses measured c for n>=4, supplied c for n=3.")
    print(" n edges  full min|first|  coord_err  rev_err    KCL_err    abs_err    scaled     c_rel_err  loss_err")
    rows = [run(n, rng) for n in SIZES]
    count, full, worst = zip(*rows)
    print("PASS:", sum(count), "of", sum(count), "locations,", sum(full), "full breaks.")
    print("Independent c and loss recovery for n>=4:", sum(count[1:]), "cases.")
    print("Max continuous coordinate error in lattice steps:",
          f"{np.max(worst,axis=0)[0]:.6g}")


if __name__ == "__main__":
    main()

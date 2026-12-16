"""One-face synthetic localization using 21 fixed physical drives.

Run python3 decode.py in the same directory as verify.py. Requires NumPy
and SciPy. All candidates are computed from the intact unit-grid formulas.
The forward simulation directly solves each damaged graph with external
series contacts. The decoder sees just the projected observations. This
tests a particular nonadaptive design, without extra measurement noise.
"""
from verify import (cube, incidence, face_baseline, maximum,
                    spectral_data, x_edge_resistance)
import numpy as np
from scipy import sparse as sp
from scipy.sparse.linalg import splu

N = 16
SEED = 29165519
ZERO = (0, 0)
ANCHOR = ((0, 6), (1, 0), (1, 6))


def design():
    """Readout triples (mask, f, g), with the reference in row zero."""
    low = ([(p, 0) for p in range(1, 6)] + [(0, p) for p in range(1, 6)]
           + [(1, 1), (2, 1)])
    extra = [(1, 0), (1, 6), (2, 0), (2, 6), (1, 1), (1, 7)]
    triples = [ANCHOR]
    for ell in (6, 7):
        triples.extend(((0, ell), f, (p, q)) for f in low
                       for p in (1, 2) for q in (0, 6, 7))
        triples.extend(((ell, 0), f, (q, 1)) for f in low for q in (0, 6, 7))
    triples.extend(((0, 6), f, g) for f in extra for g in extra)
    # Keep ordered pairs, including the identically zero f=g checks.
    return list(dict.fromkeys(triples))


def shift(m, g):
    return ((m[0]+g[0], m[1]+g[1]), (abs(m[0]-g[0]), abs(m[1]-g[1])))


def electrode_voltages(n, lap, c, r, edge, loss, drives):
    """Solve the damaged graph only for the 21 prescribed current patterns."""
    N, M = n**3, n**2
    v = sp.csc_matrix(incidence(n, edge)[:, None])
    core = lap - loss * (v @ v.T)
    P = sp.csc_matrix((np.ones(M), (np.arange(M)*n, np.arange(M))), (N, M))
    D = sp.diags(1./r)
    mat = sp.bmat([[c*core+P@D@P.T, -P@D], [-D@P.T, D]], format="csc")
    rhs = np.zeros((N+M-1, drives.shape[1]))
    rhs[-M:] = drives
    U = splu(mat[1:, 1:]).solve(rhs)[-M:]
    return U - np.mean(U, axis=0)


def measurement_design(n, triples):
    """Use reciprocity to drive g and mg and read at mf and f."""
    x, y = np.indices((n, n))
    X, Y = (np.pi*(a.ravel()+.5)/n for a in (x, y))

    def basis(mode):
        p, q = mode
        return np.cos(p*X) * np.cos(q*Y)

    ids = sorted({i for m, f, g in triples for i in (g, *shift(m, g))})
    intended = {i for q in (0, 1, 6, 7, 12, 13, 14)
                for i in ((1, q), (2, q), (q, 1))} | {(1, 5)}
    assert set(ids) == intended and len(ids) == 21
    drive = np.column_stack([basis(i) for i in ids])/n**2
    M, F, G = (np.column_stack([basis(idx) for idx in indices])
               for indices in zip(*triples))
    F /= n**2
    G /= n**2
    MF, MG = M*F, M*G
    for B in (drive, F, G, MF, MG):
        assert maximum(B.sum(axis=0)) < 1e-13
        assert np.max(np.abs(B).sum(axis=0)) <= 1+1e-13

    gi = [ids.index(g) for m, f, g in triples]
    plus, minus = zip(*[shift(m, g) for m, f, g in triples])
    pi = [ids.index(i) for i in plus]
    mi = [ids.index(i) for i in minus]
    assert maximum(drive[:, gi]-G) < 1e-14
    assert maximum((drive[:, pi]+drive[:, mi])/2-MG) < 1e-14

    def measure(volts):
        Vg = volts[:, gi]
        Vmg = (volts[:, pi]+volts[:, mi])/2
        return (MF*Vg - F*Vmg).sum(axis=0)

    ref = measure(face_baseline(n, spectral_data(n)) @ drive)
    assert abs(ref[0]) > 1e-7
    ratio = ref[1:]/ref[0]

    def project(C):
        # Works for individual vectors and for row-wise candidate arrays.
        return (C[..., 1:]-ratio*C[..., :1])/(2*(1+np.abs(ratio)))
    return drive, measure, project


def templates(n, triples, project):
    """Vectorized separated solutions for all face modes and interior edges."""
    theta = np.pi*np.arange(n)/n
    W = np.cos(np.outer(np.arange(n)+.5, theta))
    t, u, k, _ = spectral_data(n)
    G = np.cosh((n-.5-np.arange(n)[:, None, None])*k)/(2*np.sinh(k/2)*np.sinh(n*k))
    G[:, 0, 0] = 0
    potential = np.einsum('xp,yq,zpq->xyzpq', W, W, G)/n**2
    rows, labels = [], []
    for axis in range(3):
        drop = -np.diff(potential, axis=axis)
        labels.extend(pt+(axis,) for pt in np.ndindex(drop.shape[:3]))
        rows.append(drop.reshape(-1, n, n))
    D = np.vstack(rows)
    assert len(labels) == len(D) == 3*n*n*(n-1)

    def load(i):
        assert i != ZERO
        return D[:, i[0], i[1]]

    def shifted(m, i):
        # Product-to-sum, with no aliases in the selected design.
        assert m[0]*m[1] == 0
        plus, minus = shift(m, i)
        assert max(plus) < n
        return .5*(load(plus)+load(minus))

    C = np.empty((len(D), len(triples)))
    for j, (m, f, g) in enumerate(triples):
        C[:, j] = shifted(m, f)*load(g) - load(f)*shifted(m, g)
    rays = project(C)
    lengths = np.linalg.norm(rays, axis=1)
    assert np.all(lengths > 0)
    return labels, rays/lengths[:, None], lengths


def decode(obs, labels, directions):
    """Unit-vector chord distance ranks candidates by positive-ray angle."""
    unit = obs / np.linalg.norm(obs)
    residual = np.linalg.norm(directions - unit, axis=1)
    best, second = np.argsort(residual)[:2]
    return labels[best], residual[best], residual[second]


def clipped_decode(obs, labels, directions, lengths):
    """Nearest allowed response segment, with gain in [1/20,4]."""
    t = np.clip((directions @ obs)/lengths, 1/20, 4.)
    residual = np.linalg.norm(obs-(t*lengths)[:, None]*directions, axis=1)
    return labels[np.argmin(residual)]


def display(edge):
    return "(%2d,%2d,%2d,%s)" % (*edge[:3], "xyz"[edge[3]])


def main():
    rng = np.random.default_rng(SEED)
    n = N
    triples = design()
    drives, measure, project = measurement_design(n, triples)
    labels, directions, lengths = templates(n, triples, project)
    lap = cube(n)
    print("One-face synthetic localization at n=%d, seed=%d" % (n, SEED))
    print("%d fixed drives, %d ordered triples including the anchor, %d candidate edges" %
          (drives.shape[1], len(triples), len(labels)))
    print("Independent series contacts sampled log-uniformly on [0.08,12].")
    print("Coordinates denote the first endpoint and axis of a positive step.")
    print("The last columns give Euclidean distances between unit directions.")
    print("  actual edge    recovered edge    loss    bulk    max|output|   nearest   runner-up")
    # First two cases use the matched gains at the hidden corner.
    s, l = (1, 1, n-2, 0), (3, 2, n-3, 0)
    tests = [(s, .8/(1+.8*x_edge_resistance(n, s)), 1.37),
             (l, .2/(1+.2*x_edge_resistance(n, l)), 1.37),
             ((0, 0, n-2, 2), .1, 1.82),
             ((3, 6, 7, 1), .45, 1.23),
             ((9, 6, 0, 0), 1., 1.71),
             ((8, 7, 5, 2), .62, 1.14)]
    for e, loss, c in tests:
        contacts = np.exp(rng.uniform(np.log(.08), np.log(12.), n**2))
        measured = electrode_voltages(n, lap, c, contacts, e, loss, drives)
        obs = project(measure(measured))
        chosen, first, second = decode(obs, labels, directions)
        print(" %s   %s    %.5f  %.2f    %.3e    %.2e   %.2e" %
              (display(e), display(chosen), loss, c, maximum(obs), first, second))
        segment = clipped_decode(obs, labels, directions, lengths)
        assert chosen == segment == e and first < second
    print("Both angular and clipped-segment decoders recovered all %d locations. No added meter noise." % len(tests))


if __name__ == "__main__":
    main()

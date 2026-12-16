"""Numerical checks for a unit cube observed on z = 0.

Run: python3 verify.py   (Python 3, NumPy, SciPy). No input files needed.
Coordinates are (x,y,z), with n vertices per direction, indexed from 0.
All tests use floating point. These are checks of formulas, not proofs.
"""
import os
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from scipy import sparse as sp
from scipy.fft import idctn
from scipy.sparse.linalg import splu
from scipy.spatial import ConvexHull


def maximum(a):
    return float(np.max(np.abs(a)))


def cube(n):
    """Graph Laplacian, in C order (z index varies fastest)."""
    d = sp.diags([-1., 1.], [0, 1], shape=(n-1, n))
    path, eye = d.T @ d, sp.eye(n)
    return sp.kronsum(sp.kronsum(path, path), path, format="csc")


def incidence(n, e):
    x, y, z, direction = e
    start = (x, y, z)
    end = list(start)
    end[direction] += 1
    v = np.zeros((n, n, n))
    v[start] = 1.
    v[tuple(end)] = -1.
    return v.ravel()


def electrode_map(n, lap, c, r, faults=()):
    """Direct sparse solve with extra electrode nodes and a grounded core node."""
    N, M = n**3, n**2
    core = lap.copy()
    for e, loss in faults:
        v = sp.csc_matrix(incidence(n, e)[:, None])
        core = core - loss * (v @ v.T)
    # Matrix P embeds face vectors into the core at z=0.
    P = sp.csc_matrix((np.ones(M), (np.arange(M)*n, np.arange(M))), (N, M))
    D = sp.diags(1./r)
    mat = sp.bmat([[c*core+P@D@P.T, -P@D], [-D@P.T, D]], format="csc")
    balanced = np.eye(M) - 1./M
    rhs = np.zeros((N+M-1, M))
    rhs[-M:] = balanced
    u = splu(mat[1:, 1:]).solve(rhs)[-M:]
    return balanced @ u


def spectral_data(n, dtype=np.float64):
    """2D path frequencies and orthonormal DCT-II weights."""
    theta = np.arccos(dtype(-1)) * np.arange(n, dtype=dtype) / n
    weights = np.full(n, 2, dtype=dtype)
    weights[0] = 1
    w = np.sqrt(weights[:, None] * weights[None, :]) / n
    t, u = theta[:, None], theta[None, :]
    k = 2 * np.arcsinh(np.hypot(np.sin(t/2), np.sin(u/2)))
    # All face dipole traces are centered. The omitted (0,0) mode has weight 0.
    w[0, 0] = 0
    k[0, 0] = 1
    return t, u, k, w


def trace_coefficients(n, spectral, edge):
    """DCT coefficients of centered face trace from an oriented core dipole."""
    t, u, k, w = spectral
    x, y, z, direction = edge
    a, b = np.cos((x+.5)*t), np.cos((y+.5)*u)
    if direction == 2:
        return w*a*b*np.sinh((n-z-1)*k)/np.sinh(n*k)
    if direction == 0:
        a = 2*np.sin((x+1)*t)*np.sin(t/2)
    if direction == 1:
        b = 2*np.sin((y+1)*u)*np.sin(u/2)
    return w*a*b*np.cosh((n-z-.5)*k)/(2*np.sinh(k/2)*np.sinh(n*k))


def face_baseline(n, spectral):
    """Intact unit map, independent of the finite sparse solver."""
    t, u, k, w = spectral
    eigen = np.cosh((n-.5)*k)/(2*np.sinh(k/2)*np.sinh(n*k))
    eigen[0, 0] = 0
    Q = idctn(np.eye(n**2).reshape(n, n, -1), axes=(0, 1),
              norm="ortho").reshape(n**2, -1)
    return (Q * eigen.ravel()) @ Q.T


def commutators(n):
    """Balanced cosine patterns, tested under both multipliers."""
    x, y = np.indices((n, n))
    X, Y = (np.pi*(a.ravel()+.5)/n for a in (x, y))

    def mode(p, q):
        return np.cos(p*X)*np.cos(q*Y)

    designs = []
    for midx in ((1, 0), (0, 1)):
        m = mode(*midx)
        ids = [(p, q) for p in range(7) for q in range(7)
               if (p, q) not in ((0, 0), midx)]
        F = np.stack([mode(*i) for i in ids], axis=1)/n**2
        MF = m[:, None]*F
        for B in (F, MF):
            assert maximum(B.sum(axis=0)) < 1e-13
            assert maximum(np.abs(B).sum(axis=0)) <= 1 + 1e-13
        ij = np.triu_indices(len(ids), 1)
        if midx == (1, 0):
            anchor = np.flatnonzero((ij[0] == ids.index((2, 0))) &
                                    (ij[1] == ids.index((3, 0))))[0]
        designs.append((F, MF, ij))

    def C(Z):
        return np.concatenate([(MF.T@Z@F - F.T@Z@MF)[ij]
                               for F, MF, ij in designs])
    return C, anchor


def finite_checks(n=8):
    print("Small graph checks, n =", n)
    lap = cube(n)
    solver = splu(lap[1:, 1:])
    # Solve once for every face point against the uniform face distribution.
    rhs = np.zeros((n**3, n**2))
    rhs[::n] = np.eye(n**2) - 1/n**2
    U = np.vstack([np.zeros((1, n**2)), solver.solve(rhs[1:])])
    intact = U[::n] - U[::n].mean(axis=0)
    spectral = spectral_data(n)
    baseline = face_baseline(n, spectral)
    print("intact face map, max abs error              %.3e" % maximum(intact-baseline))
    assert maximum(intact-baseline) < 1e-12
    err, count = 0., 0
    for x, y, z in np.ndindex(n, n, n):
        for axis in range(3):
            if (x, y, z)[axis] == n-1:
                continue
            e = (x, y, z, axis)
            H = trace_coefficients(n, spectral, e)
            trace = idctn(H, norm="ortho").ravel()
            err = max(err, maximum(incidence(n, e) @ U - trace))
            count += 1
    print("all %d oriented edge traces, max error     %.3e" % (count, err))
    assert err < 1e-12

    rng = np.random.default_rng(54733)
    c = 1.37
    r = np.exp(rng.uniform(np.log(.08), np.log(12.), size=n**2))
    C, anchor = commutators(n)
    base_C = C(baseline)
    print("commutators tested, each case             ", len(base_C))
    print("unit anchor C_x(2X,3X)                      %+.9e" % base_C[anchor])
    assert abs(base_C[anchor]) > 1e-7
    ratio = base_C / base_C[anchor]

    def project(v):
        return (v - ratio*v[anchor])/(1 + np.abs(ratio))

    print("core conductance %.2f, series contacts [%.4g, %.4g]" % (c, min(r), max(r)))
    print("edge (x,y,z,axis)  loss    raw C error    projected error    max projected signal")
    for e, loss in [((1, 1, n-2, 0), .6), ((1, 3, 0, 1), 1.), ((2, 5, 3, 2), .45)]:
        v = incidence(n, e)
        R = v[1:] @ solver.solve(v[1:])
        h = idctn(trace_coefficients(n, spectral, e), norm="ortho").ravel()
        update = loss / (1-loss*R) * np.outer(h, h)
        measured = C(electrode_map(n, lap, c, r, [(e, loss)]))
        expected = C(update)/c
        raw = maximum(measured - base_C/c - expected)
        err = maximum(project(measured) - project(expected))
        signal = maximum(project(expected))
        print("%-17s  %.2f      %.3e         %.3e              %.3e" %
              (str(e), loss, raw, err, signal))
        assert max(raw, err) < 1e-13 and err < signal*1e-7

    spokes = [(0, 0, n-1, 0), (0, 0, n-1, 1), (0, 0, n-2, 2)]
    maps = [electrode_map(n, lap, c, r, [(e, 1.) for e in spokes if e != keep])
            for keep in spokes]
    delta = max(maximum(maps[i]-maps[j]) for i in range(3) for j in range(i))
    print("three hidden-corner cut maps, max difference %.3e" % delta)
    assert delta < 1e-11


def x_edge_resistance(n, e):
    """Triple orthonormal cosine sum in the intact cube, using O(n^2) memory."""
    x, y, z, axis = e
    assert axis == 0
    theta = np.pi*np.arange(n)/n
    w = np.full(n, 2./n)
    w[0] /= 2
    a = w*(2*np.sin((x+1)*theta)*np.sin(theta/2))**2
    b = w*np.cos((y+.5)*theta)**2
    d = w*np.cos((z+.5)*theta)**2
    lam = 4*np.sin(theta/2)**2
    yz = lam[:, None] + lam[None, :]
    bd = b[:, None] * d[None, :]
    return sum(a[j]*np.sum(bd/(yz+lam[j])) for j in range(1, n))


def gap_norms(S, D):
    """Maxima of |(delta S delta' D + delta D delta' S)/2|.

    Each delta is the difference at two arbitrary face vertices. The
    bilinear maximum can be restricted to the hull in (S,D), by linearity
    in each vertex separately. The diagonal maximum uses all pairs.
    """
    scale = maximum(S)*maximum(D)
    points = np.column_stack([S/maximum(S), D/maximum(D)]).astype(float)
    hull = points[ConvexHull(points).vertices]
    transfer = 0.
    for row in hull:
        # For each first endpoint pair, maximize and minimize the second pair.
        scores = (hull-row)[:, ::-1] @ hull.T
        transfer = max(transfer, .5*np.max(np.ptp(scores, axis=1)))
    resistance = 0.
    A, B = points.T
    for i in range(0, len(A), 128):
        a = A[i:i+128, None] - A[None, :i+128]
        b = B[i:i+128, None] - B[None, :i+128]
        resistance = max(resistance, maximum(a*b))
    assert resistance <= transfer*(1+1e-10)
    if len(A) <= 100:
        # Independent brute force over all ordered pairs of ordered pairs.
        diff = (points[:, None, :]-points[None, :, :]).reshape(-1, 2)
        brute = max(maximum(diff[k:k+80, ::-1] @ diff.T)
                    for k in range(0, len(diff), 80)) / 2
        assert abs(brute-transfer) < 1e-10
    return scale*resistance, scale*transfer


def resonance():
    print("\nHorizontal resonant pair, accessible face z=0")
    print("e_s=(1,1,n-2,x), e_l=(3,2,n-3,x), gains g_s=4/5 and g_l=1/5")
    print("loss = g/(1+g R_e), where R_e is the unit-grid intact edge resistance.")
    print("pair = max diagonal contrast, transfer = max arbitrary pair-pair contrast.")
    print("   n     loss_s      loss_l        pair       transfer       n^10 pair    n^10 transfer")
    for n in (8, 12, 16, 24, 32, 48, 64, 96, 128):
        small = (1, 1, n-2, 0)
        large = (3, 2, n-3, 0)
        loss_s = .8/(1+.8*x_edge_resistance(n, small))
        loss_l = .2/(1+.2*x_edge_resistance(n, large))
        assert .1 <= min(loss_s, loss_l) <= max(loss_s, loss_l) <= 1
        spectral = spectral_data(n, np.longdouble)
        A = 2*trace_coefficients(n, spectral, small)
        B = trace_coefficients(n, spectral, large)
        # Form the small difference before inversion. No intact response
        # is subtracted. The common factor 1/5 is applied to both gaps.
        S = idctn(A+B, norm="ortho").ravel()
        D = idctn(A-B, norm="ortho").ravel()
        pair, transfer = (v/5 for v in gap_norms(S, D))
        print("%4d  %.8f  %.8f   %.5e   %.5e    %10.5f     %10.5f" %
              (n, loss_s, loss_l, pair, transfer, n**10*pair, n**10*transfer))


if __name__ == "__main__":
    finite_checks()
    resonance()
    print("\nAll numerical consistency checks passed.")

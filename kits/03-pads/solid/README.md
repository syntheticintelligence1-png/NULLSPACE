# From a three-dimensional conducting solid to a fixed circuit inverse

The forward simulation solves a volume PDE with finite conducting blocks and finite-area complete electrodes. The inverse consumes only the real parts of 336 passive voltage contrasts and uses the existing graph atlas, directions and decision code without retraining. The design geometry is intentionally circuit-like. The numerical study does not cover arbitrary chip topologies or validate manufactured devices.

## Measured results

All 97 states were tested under three material draws. The table counts the 291 resulting scans per row on the main mesh. A unique outcome identifies the state, including its site when a fault is present. Class only means all surviving sites share the true class.

| Passive SNR | Direction | Unique | Class only | Abstained | Wrong |
|---|---|---:|---:|---:|---:|
| 60 dB | Isotropic | 291 | 0 | 0 | 0 |
| 60 dB | Toward rival | 291 | 0 | 0 | 0 |
| 50 dB | Isotropic | 291 | 0 | 0 | 0 |
| 50 dB | Toward rival | 291 | 0 | 0 | 0 |
| 45 dB | Isotropic | 291 | 0 | 0 | 0 |
| 45 dB | Toward rival | 258 | 33 | 0 | 0 |
| 40 dB | Isotropic | 256 | 35 | 0 | 0 |
| 40 dB | Toward rival | 152 | 119 | 20 | 0 |

No survivor set excluded the true hypothesis. Median filtering and verdict time ranged from 1.08 to 1.22 ms across rows, with a worst observation of 7.66 ms. Acquisition and forward simulation are excluded. The refined six cases were also unique at 50 and 60 dB for both directions.

The main mesh's maximum energy-normalized transfer mismatch to the graph was 3.524 × 10⁻⁷. The largest absolute change on refinement of six solids was 1.042 × 10⁻¹⁰. This last difference is below the conservative numerical screening estimate of 3.58 × 10⁻¹⁰ on the finer mesh, so the exact refinement difference is unresolved at that scale. The corresponding main-mesh screen was 4.85 × 10⁻¹¹. The unscaled direct solve agreed within 2.48 × 10⁻⁹ on centered complex pad voltages.

## Run

Use the recorded Python, NumPy and SciPy versions in `results.json`. The residual check expects extended-precision NumPy long doubles as available on Linux x86-64. To replay the decisions only, run the last command.

```sh
python continuum.py
python continuum.py --n 4 --out refined.npz
python crosscheck.py
python evaluate.py
```

The first two scripts need no atlas. The direct assembly check uses the saved solid observations. Evaluation reads `../stack/atlas.npz`, `../stack/directions.npz` and `../stack/decide.py`. Their SHA-256 hashes appear in `results.json`. The `--quick` switch is a smoke test and should use a separate output filename. Timings depend on the host and measure the preloaded integer filtering plus verdict only.

## Geometry and materials

Coordinates and conductivities are normalized. The domain is the interior of the union of closed unit cubes with integer lower vertices in {0,…,6}³ having at most one odd component. The 64 all-even cubes have conductivity κ = 12,000,000. The 144 other cubes are face-to-face connectors of unit length and unit cross section. Sixteen full unit-square pads cover the z = 0 faces of the first layer's 16 all-even cubes. Every other exposed surface is insulating. There are no diagonal parasitic links.

The x and y connectors have base conductivity 1, 4, 8 or 64 by level. Vertical connectors have base conductivity 20, 18 or 16 by upper level. Hypothesis 0 is intact. Hypotheses 1 through 48 multiply one vertical connector by u in [0.05, 0.20]. Hypotheses 49 through 96 use [5, 15]. In either band the position index is x + 4y + 16z, starting at zero. Each connector then receives its own multiplicative perturbation within ±0.1% and a common scale factor 1/τ.

There are three independently seeded material draws per hypothesis. Draw 0 uses the lower endpoints of u and τ = 0.75. Draw 1 uses their upper endpoints with τ = 1.25. Both use independent signs near the process extremes, with perturbation magnitude 0.000999999. Draw 2 samples the interiors uniformly. On each of 24 adjacent balanced unit drives the 16 impedances are freshly assigned permuted log-spaced magnitudes starting at 0.01, spanning 100-fold in draw 0 and 1,000-fold in draws 1 and 2, with phases uniform from −60° to 0°. These are arbitrary passive contacts in the equations and specific draws in the experiment. The model assumes that the currents are delivered even when the voltage cost is high.

## Volume solver

On each cube the independent code uses an n × n × n conforming grid of trilinear Q1 bricks. Shared vertices are merged geometrically. The discrete state satisfies the Galerkin balance law for div(σ grad u) = 0. Denote the electrode's exact surface mass matrix by M and its mean load by b = M1. The pad area is one. Eliminating the electrode voltage gives

```math
\left(K+\sum_e \beta_e(M_e-b_eb_e^T)\right)x=\sum_e b_e I_e,
\qquad U_e=b_e^T x+I_e/\beta_e,\qquad \beta_e=1/z_e .
```

The rank correction includes redistribution under passive pads. On a brick of side 1/n, the unit-conductivity element matrix multiplied by 12n has diagonal 4 and off-diagonal −1 for vertex pairs differing in two or three coordinates. The other entries vanish. This follows by tensor integration of the linear basis. The exact surface mass uses the product of the one-dimensional matrices with diagonal 2 and off-diagonal 1, divided by 36n².

For numerical conditioning, each metal vertex equals its cube's anchor plus a detail divided by 4,096. The detail at the anchor is zero. Rod-interior unknowns remain ordinary nodal potentials. The anchor at (6,6,6) fixes the gauge. This is an invertible coordinate change after grounding, with no equipotential constraint. Integer element coefficients are combined before applying the real conductivities. The bulk sparse LU is reused for each drive's complex surface correction, then one bulk-preconditioned residual refinement is applied. The main simulation has n = 2, with 1,664 bricks and 3,023 grounded body degrees of freedom. Six repeated cases have n = 4, with 13,312 bricks and 18,799 degrees of freedom.

A second code path in `crosscheck.py` uses ordinary unscaled vertex unknowns, tensor Gaussian quadrature and all 16 explicit electrode voltages. It directly factors the full complex system on 12 drives. Its larger conditioning error is expected. This is a check of assembly and signs. The inverse never receives this second code's output.

## Why the graph can predict this solid

This transfer argument applies to the specified geometry, real bulk conductivity, complex passive scalar contacts, ideal current control, and disjoint balanced drive and sensing patterns i and q. It covers the continuum weak solution as well as the conforming Q1 solutions. It uses the actual perturbed graph with no parasitic links.

For a balanced pattern D, solve the graph to obtain node potentials v and graph energy E_D. Construct a continuous trial potential p_D constant on each metal cube, linear between node values along each rod. Its energy is exactly E_D. On rods choose a flux τ_D equal to σ grad p_D. On each metal cube the desired six outward normal fluxes are constants, coming from the rods with matching normal traces, the prescribed pad density D, or zero on insulating faces. Their sum is zero by graph balance. If f⁻ and f⁺ are the outward normal densities on opposite faces, choose that coordinate of τ_D as t f⁺ − (1−t) f⁻ for t in [0,1]. This yields a globally divergence-free field in H(div).

Let R_D = τ_D − σ grad p_D. This vanishes in the rods. Convexity bounds the integrated square of each affine flux component by half the sum of its endpoint squares. Counting rod ends twice and the pad flux once gives

$$
\int |R_D|^2/\sigma \le
\left(\sum_{e} g_e^2 |v_{e+}-v_{e-}|^2+\tfrac12\|D\|^2\right)/\kappa
\le (g_{\max}+d_{\max})E_D/\kappa,
$$

where d_max is the maximum weighted node degree. The last step uses the graph Laplacian bound ‖L‖₂ ≤ 2 d_max. With at most one fault, the maximum degrees before global scaling and bond error are bounded on successive levels by 304, 334, 318 and 496. The largest edge is at most 300 before perturbation. Thus the coefficient is at most (300+496) × 1.001 / (0.75 × 12,000,000) < 8.86 × 10⁻⁵.

Write u for the actual body potential on drive i, j for its contact flux and h = u − p_i. On each unit pad, u = U − z j and ∫j = i. Because the trial potential is constant there, the weak equation tested against h and integration by parts against τ_i give

$$
\int \sigma |\nabla h|^2+\sum_e \Re z_e\int_e|j-i_e|^2
=\Re\int R_i\cdot\overline{\nabla h}.
$$

Consequently the weighted gradient error is at most the inverse-weighted norm of R_i. The measured transfer is the pairing of τ_q with grad u because q uses only passive pads. Testing with p_q and using that R_q vanishes wherever grad p_i is nonzero yields qᵀU − iᵀv_q = ∫R_q · grad h. Cauchy–Schwarz now bounds its magnitude by 8.86 × 10⁻⁵ √(E_i E_q), within the graph atlas allowance of 10⁻⁴. This is a single discrepancy budget. Further physical and instrumental modeling errors cannot each reuse it.

## Numerical error and transfer checks

The saved error columns give the largest absolute residual before refinement, largest after refinement, maximum per-drive sum of absolute residual components after refinement, a floating-point roundoff allowance, and a conditional per-channel screening estimate. Residuals are recomputed in extended precision with the original bulk and contact terms. These checks estimate numerical errors in the FE equations. They do not bound continuum discretization error.

For a residual r, the energy of the error e satisfies E(e) ≤ |r*e|, where E is bulk conductivity energy. The contact dissipation is nonnegative. On a Q1 brick, any edge difference has magnitude at most 4√(n/σ) times the square root of bulk energy. This follows by evaluating a bilinear derivative on a perpendicular face, where each one-dimensional endpoint evaluation has squared norm 4 on unit-length linear polynomials. A metal vertex is within a = 12n√(n/κ) times the square root of energy of its own anchor, by traversing at most 3n edges. Across one rod the difference of opposite face means is bounded by √(E/0.63), by integrating the axial derivative. There are at most nine rods to the grounded anchor. Hence metal vertex and electrode mean magnitudes are bounded by [9(1/√0.63 + 2a) + a]√E < 12√E. A rod interior vertex lies within n/2 edges of a metal face. Combining these bounds, every transformed coordinate is bounded by C√E with C = 45 for n = 2 and 120 for n = 4, including the 4,096 detail rescaling. Thus a centered passive feature error is at most 24 C times the residual 1-norm.

The roundoff allowance uses 512 times extended machine epsilon times the absolute operand sum, including uncombined coefficient magnitudes. The longest row has 248 real bulk coefficients, at most six terms per coefficient and at most 24 contact detail terms. The script adds 10⁻¹⁶ for final conversion. This engineering screen assumes normal round-to-nearest extended arithmetic and ordinary sparse sums. It is not a formally checked interval computation.

The post-processing step separately constructs a graph Laplacian from the recorded rod conductivities only to compare responses. It reports maximum absolute and relative differences and the largest mismatch divided by the geometric mean of the actual graph drive and sense energies. The numerical comparison uses no diagonal parasitics. No fitted parameters or graph voltages enter `continuum.py`.

## Decisions and files

Each complex solution yields the 14 passive electrode voltages minus their passive mean. The drive and electrode order is lexicographic. For the 336 real features y, noise has norm ||y||₂ 10^(−dB/20). One isotropic Gaussian direction is normalized to this norm. A second deterministic direction uses the nearest competing projected strip among the true state's assigned pair tests. This stress direction is a reproducible challenge, with no global worst-case claim. Both are reused across SNRs. The result is rounded to the nearest 10⁻⁹ tick and passed to the unchanged RMS rule with the model contract enabled. No noise is added to the drives. This SNR is defined after passive referencing, independent of the large driven contact voltages.

- `solid.npz` and `refined.npz` contain complex raw pad voltages, complex passive features, contact admittances beta, all 208 bulk conductivities sigma, connector origins, channel map, errors and mesh size. Metadata columns give hypothesis ID, draw, τ, u and contact span.
- `cases.csv` lists every survivor set and decision. The row index is local to the specified mesh.
- `results.json` summarizes aggregate outcomes, transfer and refinement checks. `crosscheck.json` records the direct-solve discrepancies.

The experiment uses one designed geometry, high conductivity contrast and a single severe vertical fault or none. It excludes instrument nonlinearities, unregistered contacts, unknown geometry and material spectra. The synthetic finite-element evidence cannot establish production yield or reliable operation at arbitrary contact voltage.

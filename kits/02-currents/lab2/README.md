# Complete-electrode experiments with fixed and adaptive currents

All data in this directory are synthetic. The code solves a static conductivity problem with finite circular electrodes, in dimensionless units. It contains no human measurements. These calculations test a specified model and local inversion procedure. They do not establish an all-parameter recovery theorem, a calibrated clinical noise tolerance, or a suitable design for an anatomical body.

## Result in one table

Each entry counts configurations in which every sphere met all three thresholds and lay on the correct side of the background conductivity. We required center error at most 0.10 times its true radius, relative radius error at most 10%, and relative conductivity-ratio error at most 20%. These computational thresholds were fixed in the test scripts. They have no clinical meaning. Recovery of contacts and background is summarized separately.

| Raw voltage noise SD | One sphere, 20 disks | Uniform-flux comparison, same one sphere | Two spheres, 20 disks | Two spheres, 25 disks |
| --- | ---: | ---: | ---: | ---: |
| 0 | 24/24 | 0/24 | 12/12 | 12/12 |
| 0.000002 | 21/24 | 0/24 | 12/12 | 6/12 |
| 0.000020 | 6/24 | 0/24 | 0/12 | 1/12 |
| 0.000200 | 0/24 | 0/24 | 0/12 | 0/12 |

There are two fixed drive patterns per layout. Each experiment retains all measured pad voltages modulo an additive constant, including the current-carrying pads. The 20-disk design uses disjoint drive supports. The 25-disk design uses full-support random currents. The designs also differ in geometry, nuisance samples, and effective signal strength. This is not a controlled comparison of the number of disks. The two-sphere experiments include a stronger geometric prior than the one-sphere experiments. No measured healthy baseline is supplied to the optimizer.

For the full-support 25-disk trial, the zero-noise medians over 24 individual spheres were 0.000840 radii in center error, 0.1466% in radius error and 0.3617% in conductivity-ratio error. The median over the 12 cases of the worst relative contact error within each case was 0.3293%. At noise SD 0.000020 the median relative ratio error rose to 23.58%, and both spheres passed in only one case. The contact estimates alone are poor indicators of reliable anomaly recovery.

The median RMS signal after projecting out diagonal effects was 0.000407 for the 25-disk test. The 20-disk cross-group RMS medians were 0.000425 for one sphere and 0.000721 for two. For this diagnostic only, the true homogeneous-body response with identical contacts is subtracted in simulation. These diagnostic differences play no role in inversion. Noise is measured in the same dimensionless units, with independent normal errors on raw pad voltages before each drive's mean is removed. The same noise direction is rescaled at the four levels within a case.

## Run

Use Python 3.12, NumPy and SciPy. The reported versions are in requirements.txt. Run from the lab2 directory. The scripts have no external data dependencies.

~~~bash
python3 -m pip install -r requirements.txt
python3 checks.py
python3 trials.py
python3 pair_trials.py
python3 generic.py
python3 scaling.py
python3 stress.py
python3 drift.py
python3 profile_check.py
python3 mobile.py
python3 twelve.py
python3 weakcheck.py
python3 oracle.py
python3 adaptive.py
python3 correction.py
python3 mismatch.py
python3 optimized.py
python3 holdout.py
python3 holdout.py --audit
python3 four.py
python3 audit.py
python3 audit_adaptive.py
~~~

Each command overwrites its own output files. The trial scripts default to three worker processes. Set the JOBS environment variable to 1 on a low-memory machine. Numerical roundoff and the iteration count can vary across BLAS and SciPy installations. The saved files include every trial, including failures.

| Entry point | Records |
| --- | --- |
| checks.py | checks.txt with independent quadrature, interface, derivative, and refinement tests |
| trials.py | trials.csv and summary.txt for 24 single-sphere configurations, 4 noise levels, 2 methods |
| pair_trials.py | pair_trials.csv and pair_summary.txt for 12 two-sphere configurations with disjoint drives |
| generic.py | generic.csv and generic_summary.txt for 12 two-sphere configurations with full-support drives |
| scaling.py | scaling.txt with local radius scaling and one-current ambiguity |
| stress.py | stress.csv and stress.txt for contact drift and geometry perturbations |
| drift.py | drift.txt with drift scaling at fixed baseline contact |
| profile_check.py | profile_check.txt with radius-dependent contacts |
| mobile.py | mobile.csv and mobile.txt for four drives and 18 movable pads |
| twelve.py | twelve.csv and twelve.txt for two threshold layouts with 10 movable pads |
| weakcheck.py | weakcheck.txt with extra resolution and complex-step checks for the weakest 12-pad directions |
| oracle.py | oracle.txt with true-body and homogeneous passive-mode controls |
| adaptive.py | adaptive.txt with one pilot-designed correction pattern |
| correction.py | correction.txt and correction.csv with the full 2+6 adaptive fit |
| mismatch.py | mismatch.txt and mismatch.csv with adaptive resolution and noise checks |
| optimized.py | optimized.txt and optimized.csv with paired noisy tests for adaptive current selection |
| holdout.py | holdout.csv and holdout.txt |
| four.py | four.txt and the notes in FOUR.md for the fixed-body check on 48 sites |
| audit_adaptive.py | audit_adaptive.txt with consistency checks for the three adaptive CSV files |
| audit.py | audit.txt with static syntax and CSV consistency checks |

model.py implements the single-sphere forward and derivative formulas. invert.py provides the disjoint layout, data representation, and nonlinear solver. two.py adds an interacting pair. Running invert.py and two.py directly gives extra development examples using different truncation levels. The trial scripts generate the reported statistics.

## Geometry, parameters and priors

The domain is the upper half-space. Outside disks on its plane the normal flux is zero. Potentials decay at infinity. Disk radius is 0.070 in all reported inverse tests. The initial two-drive recovery tests use known electrode centers. The background conductivity is 1/b. Sphere j has center (x,y,d), radius R, and conductivity kappa/b. The area-specific positive contact resistivity z_i is independent between pads and fixed across the two drives in a case. Each realization includes the endpoints 0.005 and 0.5, with the rest drawn log-uniformly between them and all positions shuffled. This spans a factor 100. The inverse allows 0.0003 through 0.89. The model uses one scalar resistivity over each disk. The primary model excludes time variation, electrode-position errors, anisotropy, and nonuniform contact patches. The final sections study violations and joint location fitting.

The code measures dimensionless voltage under currents with unit l1 norm, i.e. total positive current 1/2. invert.experiment uses 20 sites on a 5 by 4 array with pitch 0.285, independent center jitter in [-0.016,0.016] and seeds 449 and 3502 for positions and signs. Each of the two checkerboard groups contains ten pads, with five currents +0.1 and five -0.1. generic.layout uses a 5 by 5 array with the same pitch and jitter, seed 2385 for centers and 34230 for two independent Gaussian current vectors. Each vector is centered and rescaled to unit l1 norm.

The inverse knows the number of spheres. It estimates x, y, d, R, kappa for each sphere, b, and every z_i. That yields 26 unknowns for one sphere on 20 disks, 31 for a pair on 20, and 36 for a pair on 25. A centered M by 2 voltage array has 2M-2 entries after removing gauge freedom, with one further linear relation in ideal data by reciprocity. Noise is retained in both columns.

- Single sphere. True x,y are uniform in [-0.185,0.185], d in [0.335,0.465] and R/d in [0.355,0.560] with R then clipped to [0.131,0.248]. Conductivity ratios alternate between samples in [0.24,0.62] and [1.55,3.2]. The inverse boxes are x,y in [-0.28,0.28], d in [0.303,0.555], R in [0.125,0.258]. Starting geometry is (0,0,0.40,0.19).
- Two spheres. The synthetic left and right x magnitudes are uniform in [0.218,0.313], y in [-0.11,0.11], d in [0.269,0.357] and R/d in [0.41,0.57] with R clipped to [0.106,0.166]. All four contrast-side combinations occur three times, with ratios in [0.24,0.61] or [1.6,3.1]. The inverse requires exactly one center in each of the left and right boxes, with |x| in [0.19,0.36], y in [-0.19,0.19], d in [0.232,0.44] and R in [0.095,0.178]. This prevents overlap and fixes the labeling. Starting geometries are (±0.257,0,0.315,0.144).
- All true b values are in [0.85,1.19], while the inverse permits [0.60,1.70]. The optimizer tries all sign branches, κ in [0.11,0.92] or [1.08,5.0], starting at 0.42 or 2.5. Contacts and b start from an approximate homogeneous uniform-flux fit. The estimates use no true inverse parameters. Samples use NumPy default_rng, with parameter seeds 902463 + case for singles and 378811 + case for pairs. Noise seeds are twice the base seed plus the case index. Cases start at zero.

## Finite-disk forward model

Let D be the unit disk and psi_a real Zernike polynomials orthonormal under dA/pi. The constant basis function is one. The real modes of degree n and angular frequency m are

    sqrt((n+1)(2-delta_m0)) R_n^m(r) cos(m phi)

and their sine partners for m>0. R_n^m(r) = r^m P_((n-m)/2)^(0,m)(2r^2-1) with a Jacobi polynomial. On electrode i of area s = pi h^2, approximate current density by the sum of J_ia psi_a / s in unit-disk coordinates. The fixed total current is J_i0. Potential coefficients are tested against psi_a dA/pi. For the physical field the CEM condition is u + z_i j = U_i on each disk. Therefore all nonconstant coefficients of that sum vanish. With G the projected unit-background Neumann map including spheres, the symmetric matrix acting on J is

    B = b G + diag_i(z_i/s) tensor I.

Solve B_HH J_H = -B_H0 J_0 for hidden modes H. The constant coefficients of B J give the actual electrode voltages. These equations are solved simultaneously for a balanced basis, then applied to the prescribed inputs. The inverse only observes the resulting two or four columns. For a balanced drive matrix with columns spanning the chosen gauge basis, let F be its full stationary coefficient matrix. The derivative of the reduced transfer form is F^T (dB) F because the first variation on hidden modes vanishes. Geometry derivatives use centered differences on sampled basis factors and pair translations, while the coefficient and contact derivatives use the analytic matrix identity.

The homogeneous Neumann kernel is 1/(2 pi |x-y|) for x and y on the plane. Between different disks the integrals use Gauss-Legendre quadrature in squared radius and a periodic azimuth grid. For the singular same-disk kernel different angular frequencies and phases are orthogonal. For matching m and phase, the exact coupling of degrees n and l is

    8 sqrt((n+1)(l+1)) / [pi^2 h (1-(n-l)^2)(n+l+1)(n+l+3)].

One way to verify this formula uses the planar Fourier multiplier 1/|k|. The radial Zernike transform gives (-1)^((n-m)/2) J_(n+1)(k)/k. With the angular normalization the remaining integral is 2 sqrt((n+1)(l+1)) (-1)^((n-l)/2) / (pi h) times the integral of J_(n+1)(t) J_(l+1)(t)/t^2 over positive t. For an elementary evaluation, the one-dimensional Fourier transform of sqrt(1-x^2) U_n(x) on [-1,1] is pi (-i)^n (n+1) J_(n+1)(t)/t by substituting x=cos(theta), with U_n the Chebyshev polynomial of the second kind. Parseval then replaces the Bessel integral by the integral over [0,pi] of sin(theta) sin((n+1)theta) sin((l+1)theta), divided by pi (n+1)(l+1) (-1)^((n-l)/2). The last trigonometric integral equals 1/(1-(n-l)^2) - 1/(1-(n+l+2)^2), giving the claimed coupling.

The uniform-flux comparator keeps only the constant mode, with exact disk averaging of both inputs and outputs and all contacts still fitted. This deliberately suppresses within-disk current redistribution. These results concern that specific approximation.

## Scattering in the volume

Use real spherical harmonics Y_lm normalized so that the sum of Y_lm(a) Y_lm(b) over the 2l+1 real modes equals P_l(a dot b). For a sphere at c define each sampled decaying mode

    V_lm(X) = sqrt(R) R^l Y_lm((X-c)/r) / r^(l+1),    r = |X-c|.

The sphere's constant scattering term vanishes. For l>=1, matching potential and flux on the spherical interface gives the regular-to-scattered coefficient

    beta_l = l (1-kappa) / (l (1+kappa) + 1).

The plane has Neumann reflection. Include each mirror sphere at negative depth, with angular parity (-1)^(l+m). The self-image translation in a common m and phase block is

    T_jl = (-1)^(j+l) (j+l)! (R/(2d))^(j+l+1)
           / sqrt((j-m)!(j+m)!(l-m)!(l+m)!).

This follows by matching the leading cylindrical radial power rho^m near the positive axis and expanding (2d+z)^(-l-m-1). For two spheres the off-diagonal blocks include both the direct and the plane-reflected translation. The code projects the other's decaying modes against the target's regular modes on its sphere by Gaussian polar and periodic azimuth quadrature. It uses L+6 polar nodes and 2(L+6)+1 azimuths, and enforces transpose symmetry between the two cross blocks. The checks evaluate both orders independently.

For sampled multipole-to-disk couplings V (one row per retained multipole), solve A = (I - beta T)^(-1) beta, where beta is diagonal. The correction to the unit-background Neumann kernel projected on the disk space is V^T A V / pi. The factor 1/pi is the product of the incident field normalization 1/(2 pi) and the factor two for the reflected outgoing field on the plane. The linear system sums repeated scattering within the retained multipole orders. There is no Born or single-reflection approximation.

## Inverse and verification boundaries

The synthetic data and the inverse use different truncations and quadrature nodes in the same mathematical model and software. Hence this is a cross-resolution test, with shared modeling assumptions. There is no external independent PDE implementation or human validation. The CEM fits use the lowest residual among sign branches on the coarse model and refine its parameters at the intermediate resolution. The solver is SciPy bounded nonlinear least squares with Jacobian-based parameter scaling. It has no guarantee of finding the global minimizer.

| Stage | Disk degree | Multipole degree | Radial nodes | Azimuths | Azimuth shift, in steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Synthetic truth | 12 | 13 | 10 | 32 | 0.55 |
| Initial CEM optimization | 4 | 7 | 5 | 16 | 0.20 |
| CEM refinement | 6 | 9 | 6 | 20 | 0.20 |
| Uniform-flux comparison | 0 | 9 | 6 | 20 | 0.20 |

Each coarse branch allows 65 residual evaluations. The CEM refinement allows 25 more. The maxit columns count final fits reaching their evaluation cap. In particular in the 25-disk pair experiment one final fit per noise level reached its cap. All returned estimates are included. The scripts retain the full fitted parameters, errors and final optimizer statuses in CSV files. A positive termination status alone does not imply a correct reconstruction.

The validation script compares the analytic uniform disk energy with a radial integral, checks potential and normal-flux transmission on sphere points outside the expansion construction, tests retained and omitted CEM moments, checks reflection coefficients, and compares the Jacobian with finite differences. In the 25-disk example the largest centered-voltage change from the synthetic-data resolution to a higher (14,16) resolution is about 1.62e-6, while the maximum change after projection off diagonal effects is 8.99e-9. Changes in the unresolved modes are material when estimating contacts. These are empirical comparisons at selected inputs. They do not provide rigorous truncation bounds over the whole parameter set.

## Local power laws and one-current ambiguity

Run python3 scaling.py to rebuild scaling.txt. This uses the intermediate discretization, the 25-disk array and one sphere at (0.072,-0.114,0.402) with conductivity ratio 0.37 and background resistivity 1.04. The first test takes the derivative of the centered voltage array for the two fixed generic drives and projects it orthogonally away from the derivatives for all 25 contacts and the bulk b. It uses parameters (x,y,d,log R,kappa). With successive halvings of radius, the first four singular values decrease by factors approaching 8 and the fifth by a factor approaching 32. The contact values in this sweep are a seeded permutation of 25 geometrically spaced values between 0.005 and 0.5. The calculations use derivatives of the model rather than noisy measurements of tiny field differences. These local rates at one geometry and parameter family alone cannot establish a uniform theorem.

In a separate test the true ball has radius 0.18 and all contacts start at 0.04. After translating its center along x, the solver fits only the contacts in [0.005,0.5] against drive 1. The first drive is either the first dense pattern or a pair of ±0.5 currents at electrodes 0 and 24. The second dense drive is held out of the fit. In the dense example the 0.01 displacement gives maximum voltage discrepancies 3.33e-16 on the fitted column and 8.48e-5 on the held-out column. For the two-active-pad first drive, a shift of 0.001 fits to 8.88e-16 but a shift of 0.01 does not fit at the prescribed contact bounds. These are numerical comparisons in one fixed discretization. Machine-scale residuals do not certify exact equality in the continuum.

## When the model assumptions fail

Run python3 stress.py to regenerate stress.csv and stress.txt. The first eight single-sphere cases are subjected to 128 fits in total, on the same 20 nominal disk sites. Compare the earlier disjoint patterns with two dense zero-sum Gaussian patterns normalized to unit l1 norm, random seed 34230 with an array of shape (20,2). There is no added voltage noise. In all fits the optimizer assumes exact nominal centers and one static contact per pad. Each violation is applied separately.

The contact drift sign on each pad is sampled using seed 741100 + case. Only the second pattern's actual contacts change, multiplying their nominal values by 1 plus or minus the stated fraction. In the geometry tests each physical disk center is translated by a fixed distance in an independent random direction from the same generator. Those translated centers are used for both physical drives and remain unknown to the optimizer.

| Violation | Disjoint supports | Dense supports |
| --- | ---: | ---: |
| None | 8/8 | 8/8 |
| 0.01% contact drift | 8/8 | 2/8 |
| 0.1% contact drift | 8/8 | 0/8 |
| 1% contact drift | 8/8 | 0/8 |
| 10% contact drift | 4/8 | 0/8 |
| Center shifts 0.00001 | 5/8 | 7/8 |
| Center shifts 0.0001 | 1/8 | 3/8 |
| Center shifts 0.001 | 0/8 | 0/8 |

These are eight configurations with two particular drive choices. They illustrate sensitivity rather than a universal performance ranking. The dense currents differ in strength between electrodes. In particular disjoint support does not protect the decoder from electrode-position errors.

Run python3 drift.py to regenerate drift.txt. This separate radius sweep uses the intermediate model on a single fixed sphere, with z_i equal to 0.08 on drive 1 and 10% higher or lower on drive 2, signs sampled with seed 232. In the disjoint configuration each electrode is active on only one pattern. The synthetic static comparator is assigned that electrode's active contact value. The maximum discrepancy in its two columns decreases roughly as h^3 for sufficiently small h. For the dense configuration, the two dynamic columns are compared with the first contact state, then a Euclidean projection removes all shared diagonal effects from the stacked centered voltage array. This diagnostic grows roughly as h^(-2). The two diagnostics measure forward response changes, not the error of an optimized nonlinear inverse.

For stable calculation of very small discrepancies we used the exact finite-dimensional identity

    Z(z') - Z(z) = F(z')^T diag_i((z'_i - z_i) / s) F(z)

where the diagonal action is repeated on each basis mode and F denotes the stationary flux matrix in the balanced basis. It follows by testing each state's linear equations with the other state's current modes. The constant contributions use the commanded currents directly, so a passive pad has precisely zero total current. The comparison avoids subtracting two nearly equal large voltages. The test uses floating-point arithmetic throughout.

## Radius-dependent contacts and the profiled contact equation

Run python3 profile_check.py to regenerate profile_check.txt. The first diagnostic repeats the disjoint discrepancy with all first-drive contacts 1.5 h and second-drive contacts 1.5 h (1 ± 0.1). In this regime its final halving slope is approximately 1.99, compared with 3 for contacts bounded away from zero.

The second diagnostic uses the 25-disk dense geometry and holds the vector of contact-to-radius ratios constant. Here d_i denotes each isolated disk's self impedance at the current background. Let A map a diagonal to the two centered voltage columns it induces, vectorized in row-major order, and let T be its Moore-Penrose inverse. The response has the form Y = A d + f + e. The script evaluates the operator norm of T times the derivative of e with respect to d, the local linearization of the contact update up to a minus sign. For each isolated disk, the derivative of d_i with respect to z_i is the squared norm of its unit-total stationary flux coefficients divided by disk area. The script computes the derivative of Y with respect to z, divides each column by the corresponding scalar derivative, and subtracts A. The final slope of the resulting contraction norm is approximately 3. This tests a derivative at particular inputs. The nonlinear recovery trials in this directory use joint bounded least squares rather than this fixed-point method.

## Four drives with unknown disk centers

Run python3 mobile.py to regenerate mobile.csv and mobile.txt. Fit both planar coordinates of every pad except two known anchors. The current supports are fixed by electrode number. All 20 contacts remain unknown and static, including at the two anchors. There are 62 scalar unknowns, counting six for the sphere and background, 20 for contacts and 36 for planar placement. Four mean-free voltage columns give at most 4(20−1)−6 = 70 independent real outputs after reciprocity. Each drive uses all 20 voltages. The two fixed pad locations remove rigid motions and fix a reference length.

The nominal 20-pad array and the two ten-pad checkerboard groups A and B are as above. The first three patterns are a 10 by 3 standard Gaussian array (seed 9277) on A, mean-centered on A separately and each scaled to unit l1 norm. The fourth is the previous ±0.1 pattern on B. Pad indices 0 and 18 in A are pinned, counting from zero. There is a single unknown position per movable pad throughout the four measurements. Simulated offsets have magnitude 0.001 with directions from the earlier geometry stress test. Two anchors always have zero offset. This experiment uses the first eight single-sphere cases. After constructing all four columns at the displaced centers with the higher-resolution synthetic model, Gaussian noise with seed 117636 + case is added before centering. The noise direction is common to the two levels in each case.

Two fits use the same four measured columns. The joint fit allows each coordinate of each movable pad to vary by ±0.008 from nominal. The fixed-layout comparison treats every offset as zero. Both start with zero offsets, sphere geometry (0,0,0.40,0.19), and contacts and background from linear least squares on the homogeneous constant-mode model. Each contrast branch uses up to 70 residual evaluations at the coarse resolution, then the lower residual branch uses up to 30 more at intermediate resolution. The single-sphere success criterion remains unchanged. Offset error is an additional diagnostic, excluded from the success criterion.

| Fit | Raw noise SD | Sphere passes | Median center error / R | Median across cases of worst pad error | Final fits reaching cap |
| --- | ---: | ---: | ---: | ---: | ---: |
| Joint | 0 | 8/8 | 0.000501 | 0.00000649 | 3 |
| Joint | 0.000002 | 7/8 | 0.01427 | 0.000134 | 2 |
| Nominal | 0 | 0/8 | 0.6774 | 0.001 | 1 |
| Nominal | 0.000002 | 0/8 | 0.6773 | 0.001 | 1 |

In noisy joint case 2 the residual norm was about 0.000007, yet the center error exceeded 0.15 radii and the conductivity-ratio error exceeded 35%. All final fits reaching their evaluation caps are included in these statistics.

For the placement Jacobian the homogeneous interdisk kernel derivative with respect to its first point is −(x−y)/(2 pi |x−y|³). Each self block is invariant. Moving one disk in either planar direction also changes its block of the incident multipole samples by minus the corresponding sphere translation derivative. Differentiate the reduced form by the same stationary-flux identity as for contacts. The first case has a relative 2-norm directional derivative error of 6.71e−9 in a centered finite-difference test on motion variables. At the first truth with no anchors the smallest six singular values include three at or below 3.5e−14 and then a jump to 8.4e−6. Simultaneous planar rotation and translation of the entire configuration preserve the physical measurements.

With anchors the 80 by 62 centered voltage Jacobian has numerical rank 62 in all eight cases at intermediate resolution. Its condition number ranges from 3.67e5 to 2.72e7 in raw units, and from 1194 to 4336 after scaling each column to unit Euclidean norm. Reported body singular values use the six geometry, ratio and background columns after orthogonal projection off the other columns. Numerical rank uses the NumPy default tolerance. The large condition numbers depend on the chosen parameterization and indicate sensitivity even in these idealized simulations. The ranks are numerical checks at specific points.

## Local four-drive test at the dimension threshold

Run python3 twelve.py to regenerate twelve.csv and twelve.txt. For M=12 the four-pattern reciprocity count is 4(12−1)−6 = 38. This equals the count of unknowns, comprising six sphere and bulk coordinates, twelve contacts, and twenty placement coordinates. The voltage Jacobian has storage shape 48 by 38, with four removed column means and six reciprocity constraints. We use two fixed designs.

- The label "certificate" refers to the six source sites and integer patterns of the accompanying analytical construction. Take the first six planar sites equal to 0.2 times the list (0,0), (1,0), (2,0), (5,4), (3,4), (−3,−3), translated afterward by (−0.2,−0.1). Indices 0 and 1 are fixed. Six extra sites are sampled in the square [−0.56,0.56]², seed 78537, accepting a site only if its separation from all earlier sites exceeds 0.225. The four current values at each site are specified in twelve.threshold_layout. In particular the added sites each receive 0.1 on pattern four before rebalancing at site zero and scaling each column to unit l1 norm. This is one finite numerical choice of parameters. The analytical certificate concerns the six-site subproblem.
- The label "checker" uses the 4 by 3 grid of pitch 0.315 with the same jitter law as the 20-pad layout. Indices 0 and 10 are fixed. On one checkerboard group of six pads, three Gaussian columns (seed 9277) are balanced and l1-normalized. The fourth pattern is a random permutation of three positive and three negative equal currents in the other group (seed 3502).

In both designs the first eight sphere and bulk draws are retained. Each case draws 12 contacts by the previous rule and 10 independent angles with seed 45011 + case. Actual movable centers are offset by 0.001. The inverse starts them at zero, with coordinate bounds ±0.008. A stronger prior supplies the nominal sphere center by rounding each true coordinate to the nearest multiple of 0.05. Each center coordinate starts at that nominal value with bounds ±0.035 around it. The sphere radius and conductivity ratio, contacts, bulk and both contrast branches use the previous starts and bounds. Both branches permit 75 residual evaluations at intermediate resolution. The lower-residual branch is retained. No additional noise is used.

| Layout | Raw Jacobian condition range | Unit-column condition range | Numerical rank |
| --- | ---: | ---: | ---: |
| Six-source construction | 2.28e6–1.13e8 | 5574–80750 | 38 for 8/8 |
| Checkerboard | 1.14e6–3.09e9 | 5465–2.69e6 | 38 for 8/8 |

| Layout | Synthetic truth | Sphere passes | Median center error / R | Final fits reaching cap |
| --- | --- | ---: | ---: | ---: |
| Six-source construction | Same resolution | 6/8 | 0.01970 | 6 |
| Six-source construction | Higher resolution | 6/8 | 0.01797 | 6 |
| Checkerboard | Same resolution | 8/8 | 0.02026 | 7 |
| Checkerboard | Higher resolution | 8/8 | 0.02000 | 7 |

Same-resolution tests reuse the same discretization for the forward and inverse maps. The higher-resolution tests use the initial study's synthetic truth resolution. The failed six-source fits in cases 2 and 6 reached the evaluation cap at both resolutions. Their higher-resolution truth residual norms after fitting were 1.13e−7 and 8.55e−7, while the conductivity-ratio errors were 31.3% and 22.2%. Local rank alone provides limited guidance about practical conditioning or the behavior of this optimizer. This small sample, with many capped fits and a supplied approximate center, cannot establish a reliable minimum design for noisy experiments.

The audit.py command checks the Python files for syntax errors and rederives all sphere thresholds from the stored fitted coordinates across the six nonadaptive CSV files. It also checks that the reported maximum placement errors and condition-number ratios agree with the exported values. The bookkeeping check does not rerun the optimizer or validate the underlying physical model.

Run python3 weakcheck.py to test the least sensitive right singular direction from the case with the smallest singular value in each twelve-pad layout. The check uses a complex perturbation of amplitude 1e−22 on the unreduced bilinear form with stationary fluxes. Complex squared distances use sums of coordinate squares without conjugation. The relative errors in those two directional derivatives are 2.16e−7 and 4.87e−6 respectively. Recomputing the two minimum singular values at the higher resolution changes them from 5.22e−7 to 5.24e−7 for the six-source example and from 1.55e−8 to 1.60e−8 for the checkerboard. This adds a precision check of the weakest numerical directions.

## Suppressing passive contact effects with an adaptive current

The next experiments use one fixed sphere. Its center is (0.072,−0.114,0.402), radius 0.216, conductivity ratio 0.37 and background resistivity 1.04. These parameters specify the simulation. Only the diagnostic labeled oracle receives them as design inputs. All experiments here use the 20-pad patch at successive radii h = 0.07 / 2^j for j from 0 to 6. They start at the intermediate model resolution. There is a separate higher-resolution truth check below.

Select two passive disks p and q. A current is supported on the other 18 pads. For design, use the averaged field produced by a uniform density on each source disk under a specified body model, ignoring the unknown contact values. Each passive disk supplies four linear constraints on this field.

- Both degree-one Zernike coefficients vanish.
- The degree-two radial coefficient vanishes.
- The planar bi-Laplacian vanishes at the center of the disk.

Together with zero total current there are nine rows. The script checks their numerical independence, projects a target vector onto their common null space and scales the projected pattern to unit l1 norm. This is a mixed disk-mode and point-derivative construction. It differs slightly from setting all point derivatives to zero. During development, directly suppressing the fourth radial coefficient caused loss of relative precision in the drive comparison for the smallest disks, so the implemented fourth row uses an analytical derivative.

To compute the final row, the fourth normal derivative of the smooth harmonic field equals the planar bi-Laplacian by the Laplace equation. For the homogeneous contribution the kernel derivative is 9/(2 pi |X−Y|^5), averaged over each source disk. For the spherical multipoles the fourth derivative replaces V_lm by V_(l+4,m) times the product over j=1,...,4 of sqrt((l+j)^2−m^2), divided by R^4. Even-order derivatives have matching reflection signs. The identity follows by applying the derivative recursion for the decaying solid harmonics four times. This evaluation avoids subtracting nearly equal disk averages.

Run python3 oracle.py. With p=6 and q=13, set the two passive contact values to 1.1 and 0.9 times their original values, respectively. Every other contact stays fixed for this comparison. Compare the absolute change in the differential voltage U6−U13 for a balanced target, a target subject to the constraints in the homogeneous field, and the same target constrained in the true field. The target is standard Gaussian with seed 41027. The starting contact scales are 0.08 and 1.5h. For heterogeneous tests multiply each by exp(U) with independent U uniform on [−1,1] from seed 511. The script also logs equal-contact cases.

Run python3 adaptive.py. Fit the six unknown coordinates from only the undriven groups of the two disjoint pilot patterns. Use the exact disk average within the chosen quadrature, with all nonconstant flux modes omitted. Center each passive group separately. Try the two contrast branches and keep the smaller residual. Disk-averaging terms are included even though the unknown contact effects are ignored in this pilot. Use that estimate in place of the oracle body for the next current. In this experiment the initial contacts are common to the pilot patterns. The comparison of third-drive responses changes only the two passive contacts.

| Heterogeneous contact scale | Balanced target | Homogeneous constraints | Oracle | Pilot-designed |
| --- | ---: | ---: | ---: | ---: |
| 0.08 | 3.063 | 2.993 | 5.963 | 6.044 |
| 1.5h | 2.053 | 2.008 | 3.954 | 3.955 |

Numbers are final halving slopes log2(previous discrepancy / current discrepancy). At equal contact values the final oracle slope for 1.5h is 5.15. The slopes change appreciably with h and may be affected by cancellation. These trends concern individual drive and contact choices. Passive discrepancies are evaluated by the stationary cross-energy identity above, enforcing the prescribed zero totals directly. In particular values such as 7e−20 are computed from products of flux coefficients. They are below ordinary floating-point subtraction accuracy for the two voltages. They are neither resolved experimental signals nor interval enclosures. The predicted anomaly response on the pilot-designed drive, evaluated against a simulated homogeneous body with the same contacts, approaches 2.31e−4 in both regimes.

## Adaptive inversion with independent contacts on every drive

Run python3 correction.py. Each complete measurement now uses two pilot currents followed by six adaptive currents. On every one of the eight patterns draw each true contact independently as z = s exp(U), with U uniform on [−1,1]. Use an 8 by 20 array with seed 848331. Reuse this same realization as h varies and in both regimes, s=0.08 and s=1.5h. The inverse knows the nominal contact scale s. It does not receive individual contact draws.

The two pilot measurements determine the six-coordinate estimate as above, with the updated contacts of each pattern. To select the next six currents, form 66 candidate passive pairs among sites 1,4,5,6,8,9,10,11,13,14,15,18. For each pair project 1200 normal random targets using the pilot estimate, with generator seed 653169 for the entire sequence. Take the normalized candidate with largest minimum absolute active current. Compute its passive differential-voltage derivatives with respect to the six body coordinates in the uniform-density disk model at the pilot estimate. Stack the 66 rows, normalize the columns, and use column-pivoted QR of the transpose to select six pairs. No true location, conductivity or contact value is used in this selection. The selected pairs can change with h. The CSV records each choice.

On each of these six drives use one passive difference and 18 active voltages relative to the second passive pad. The nonlinear fit assigns the nominal scale s to each of the 12 unobserved passive contacts. It solves 114 equations for the six common body coordinates and 108 independent active contact values. The 114 equations use only the six new drives. Start from the pilot body estimate and estimate active contacts from uniform-density voltage residuals. Use damped Newton iterations, with the active residuals weighted by disk area for the line search. The reported profiled condition number is for the 6 by 6 derivative after eliminating all active contacts by the linearized active equations.

| Regime | h | Pilot error | Corrected error |
| --- | ---: | ---: | ---: |
| Fixed | 0.070000 | 2.63e−1 | 8.11e−3 |
| Fixed | 0.008750 | 1.58e−4 | 4.30e−8 |
| Fixed | 0.004375 | 2.64e−5 | 7.17e−10 |
| Fixed | 0.0021875 | 3.73e−6 | 1.16e−11 |
| Scaled | 0.070000 | 2.63e−1 | 6.82e−3 |
| Scaled | 0.008750 | 7.80e−4 | 1.91e−7 |
| Scaled | 0.004375 | 2.53e−4 | 7.93e−9 |
| Scaled | 0.0021875 | 7.07e−5 | 3.72e−10 |

The table gives Euclidean errors in (x,y,d,R,kappa,b), without parameter weighting. It is a contact-bias diagnostic at identical truth and inverse resolutions with no added noise. The three successive fixed-scale halving slopes ending at 0.0021875 are 5.827, 5.906 and 5.945. The smallest-radius corrected error reaches 8.2e−14, where floating-point and stopping effects prevent a reliable inference from that final slope. The scaled-contact slopes ending at the smallest radius are 4.591, 4.415 and 4.235. These observed powers do not imply comparable behavior in the presence of discretization error or noise.

Run python3 mismatch.py to see the limitations. The synthetic observations now use the higher-resolution model with the inverse still at the intermediate resolution. In both contact regimes the fitted body error approaches about 3.48e−6 as h decreases, with no added voltage noise. In a second test independent normal errors of SD 2e−6 are added to every raw pad voltage before differencing, reusing a single 8 by 20 draw with seed 40810 across h and both regimes. Under that noise realization, correction worsens the pilot for every h at or below 0.035. At h=0.004375 with fixed contact scale the pilot error is 0.00100 and the corrected error is 0.02395. The 114-equation system can fit noisy data very closely even when the parameter error increases. No claims about statistical reliability follow from one realization.

## Improving the six currents under voltage noise

Run python3 optimized.py. This extends the fixed-scale higher-resolution truth check with twelve Gaussian draws of SD 2e−6 per raw pad (seeds 40810 to 40821). The same sphere, contact array and pilot are used by both methods. Each realization is paired across designs and radii. The first seed is the earlier mismatch example. The remaining eleven seeds are new. There is one contact array for the whole comparison, with fresh independent contacts across the eight patterns within a case.

The original method chooses among 66 pairs by pivoted QR as above. The new method considers all 190 passive pairs. For each pair let Q span the null space of its nine constraints and let B be the six-coordinate passive response derivative applied to Q. Use the uniform-density disk model at the noisy pilot estimate for those derivatives. Concatenate the B blocks to obtain a matrix with six rows. Its left singular vectors, divided by the corresponding singular values, emphasize weak directions. Draw 84 targets in this frame, comprising the six coordinate directions and 78 standard Gaussian directions, using seed 140815. Map each through B transpose and project back by Q. Include a second set perturbed by Gaussian coefficients of SD 0.035 in normalized null-space coordinates. Normalize every pattern to unit l1 norm and reject any with an active entry smaller than 0.0015 in magnitude.

For a six-row response matrix R, minimizing the squared Frobenius norm of its inverse minimizes the predicted sum of coordinate variances for independent differential voltage noise of identical variance in the uniform model. Start from three pivoted selections with different column scalings. Improve each by exchanging one row at a time, testing all feasible candidates while keeping passive pairs distinct. Each trial uses the rank-one inverse identity. Stop after eight sweeps or when no row changes. Retain the best of the three resulting designs. This finite search is a heuristic without a global optimality guarantee. It changes both the candidate pool and the selection objective.

The separate predicted RMS diagnostic uses the fuller finite-electrode derivative at the pilot and nominal contacts. Eliminate the active contact columns, retain the correlation due to shared voltage references and propagate independent errors on the six final raw voltage arrays. This conditional calculation holds the selected patterns fixed. The paired nonlinear simulations themselves repeat the noisy pilot and the entire pattern selection in every trial.

| h | Pilot RMS error | Original RMS error | New RMS error | New better than original | New better than pilot |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0.07 | 0.2633 | 0.03203 | 0.01186 | 10/12 | 12/12 |
| 0.035 | 0.01225 | 0.02716 | 0.006651 | 11/12 | 10/12 |
| 0.004375 | 0.006498 | 0.03307 | 0.004825 | 12/12 | 4/12 |

Each RMS averages the squared Euclidean parameter errors over the twelve draws, then takes the square root. The last row illustrates a limitation. Despite lower RMS, the new design has a higher median error than the pilot at that radius (0.004137 versus 0.003792). The original and new final fits use additional measurements beyond the two-drive pilot. This is one synthetic configuration with few noise draws. The comparison does not show a general advantage over two pilots or an optimal current selection rule. Discrete design choices can vary across numerical libraries due to singular-vector signs, null-space bases and near ties in the fitted criteria.

Run python3 audit_adaptive.py to verify the 114 exported adaptive pilot and corrected errors against the stored coordinates. It also checks the number of distinct passive pairs per design, reported active-current minima and the optimized lower bound. The initial six CSV files and these three adaptive files share simulation cases. Row counts should not be interpreted as counts of independent subjects or unique parameter configurations.

## Paired test of the two feedback rules on new spheres

Run python3 holdout.py to repeat the nonlinear fits. Run python3 holdout.py --audit to regenerate the statistics from the 72 stored rows and compare them with holdout.txt. The rules and sphere success thresholds were held fixed from the earlier tests. The pilot uses two drives. The original and optimized designs add six more drives each.

For index i from 0 through 23, sample the six body parameters with random_problem(19000+i,20). Replace its contacts with independent draws for all eight patterns, using scale 0.08 and seed 218100+i. The Gaussian pad noise has standard deviation 2e−6 and seed 518100+i. Both methods share the same noisy pilot, body, contact histories and noise samples, and the same draws are reused across all three radii. The higher-resolution model generates the observations. The intermediate model is used for selection and reconstruction. We include all fits.

| h | Pilot passes | Original passes | Optimized passes | Optimized lower 6D error than original | Optimized lower 6D error than pilot |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0.070000 | 1/24 | 19/24 | 22/24 | 19/24 | 23/24 |
| 0.035000 | 14/24 | 15/24 | 22/24 | 23/24 | 22/24 |
| 0.004375 | 23/24 | 13/24 | 22/24 | 20/24 | 17/24 |

The six-dimensional error includes background resistivity. A sphere pass applies the individual thresholds defined at the start of this file. The criterion can favor the pilot even when the optimized median error is smaller. These are 24 paired synthetic cases. The number of rows is larger because we reuse the bodies at three disk radii. None of these runs tests the separate four-passive-disk bound in the paper.

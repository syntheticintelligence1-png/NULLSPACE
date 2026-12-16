# Algebra and recovery results in Lean 4.19

These seven standalone modules check the statements below. They assume the
continuum estimates and the ideal observation bound. They do not check
the complete electrode model PDE, rank and sampling arguments, disk
asymptotics or existence of effective thresholds for physical parameters.

## Rebuild

With elan and network access for the initial Mathlib setup, run the following
from this directory.

~~~bash
lake update
lake exe cache get
lake env python3 build.py
~~~

The local run used lean on PATH and a precompiled Mathlib 4.19 dependency
tree on LEAN_PATH. With that setup python3 build.py suffices. The script
runs all files from source, imports all seven together, and checks the
reported theorem dependencies. The build directory is temporary.
The log is in check.log.

## What is checked

- Stability.lean works with metric spaces and two data blocks. For parameter
  distances D and Z and data distances ΔP and ΔQ, assume aD ≤ ΔP+bZ
  and cZ ≤ ΔQ+dD with positive a,c and nonnegative b,d. When ac > bd
  the two bounds obtained by elimination are sharp for this comparison
  system. The module proves joint injectivity and bounds for noisy fits.
  Its Model derives the two inequalities from an ideal lower Lipschitz
  bound and upper Lipschitz bounds on additive terms p and q.
- ContactBox.lean proves completeness and nonexpansive clipping for a
  product of independent closed lower rays. An extension lemma handles
  body-dependent floors when applied to the remainders alone.
- Profile.lean proves existence, uniqueness, convergence, geometric error
  and a posteriori bounds for contact iteration z ↦ clip(v − q(x,z)).
  It also proves that for fixed contact-channel data v the profiled map
  retains a uniform inverse inequality. A projected profile need not
  fit an arbitrary noisy contact observation exactly.
- Finite.lean proves a finite stopping rule and a near-minimizer guarantee
  given a comparison body within a prescribed net spacing. In particular
  finite_recovery supplies a common finite iteration count and existence
  of a minimizer on a finite body grid, with bounds for every minimizer.
  Its δ means body-metric net spacing.
- TwoDrives.lean cancels the diagonal and two independent voltage gauges
  when one current vanishes at each reference and receiver currents have
  prescribed ratios. It proves an explicit diagonal left inverse and
  error bounds.
- Diagonal.lean treats arbitrary pairs of currents in reference coordinates.
  Under a nonzero pivot determinant and coverage of every row it constructs
  the left inverse and proves that projected data agree exactly when the
  observations differ by an applied diagonal shift. It bounds the effect
  of measurement error on the pivot and row extraction.
- Material.lean verifies the determinant of the actual real partial
  derivatives of the two ball coefficients, its nonvanishing for positive
  radius and positive nonunit contrast, a finite secant inequality and
  global injectivity. The formulas for the material coefficients are the
  inputs to this file.

All distances in finite real product spaces use the supremum metric.
The clipping model uses the effective self term as contact coordinate.
A diagonal shift is a mathematical part of the voltage model. Its exact
removal from a projection does not remove the finite-disk remainder.

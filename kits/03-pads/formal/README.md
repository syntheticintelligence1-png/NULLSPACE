# What the machine-checked boundary covers

Research only. H and I are model labels. The mathematics allows an absent verdict and makes no treatment recommendation.

## Results

Lean 4.19.0 checked 52 named theorems. The recorded check imports all seven compiled modules together and prints dependencies for every theorem. The allowed set is `propext`, `Classical.choice`, `Quot.sound`. The modules use no proof placeholders. See `check.log` for the run and nine executable tests.

- **Decision.lean** uses only Lean's standard library. The executable decoder filters complete rows by inclusive integer inequalities on every coordinate. The answer is a reportable label exactly when the survivors are nonempty and unanimous for that label. An arbitrary other class can veto. The region list represents a union, with no averaging. If a true row fits and includes the true location then that location is in the union. A covered H row precludes an I report.
- **Spectral.lean** proves a complex identity, contraction and transfer bound in a complex inner product space. Given b = x + t and Re ⟨x,t⟩ ≥ 0, the norm squared of 2x − b equals the norm squared of b minus 4 Re ⟨x,t⟩. With the additional normalized identities U − L = ⟨a,b⟩ and V = U − ⟨a,x⟩, the squared complex distance of V to (U + L)/2 is at most ‖a‖² ‖b‖² / 4. Inner products are conjugate-linear in the first argument.
- **Bridge.lean** composes the disk inequality with real or imaginary projection, a bound on center displacement, bounded complex noise, digitization, and the decision rule. Each coordinate has a witness. The final theorem `report_from_transfers` says any report equals the label of the supplied true row. All transfer quantities must be expressed in the same output units. For example, in nanovolts, absorb drive and scaling into the normalized identities, include uncertainty in the midpoint and its rounding in the offset, and budget the observed rounding separately.
- **Perturbation.lean** checks the branchwise first-order bound, exact second-order identity and transfer error budget under an energy-normalized operator bound. It also checks energy growth, monotonicity of the via update coefficient, the clipped maximum of the effective via conductance, and bilinear interpolation using four shared convex weights.
- **Strips.lean** checks passive series-contact cancellation for disjoint supports on equipotential nodes. It proves bounds on the clean signal norm, directional projections of process uncertainty, peak or RMS error and conversion to integer ticks. A strip has integer normal w and closed integer limits. The executable predicate `stripTest` accepts a site when all its assigned projections pass. The theorem `strip_unique` proves uniqueness of any covered site under strict pairwise separation. The theorem `strip_class` allows multiple surviving sites if the competing classes are all separated.
- **Oracle.lean** proves exact overlap of two relative-error balls iff ‖x−y‖ ≤ r(‖x‖ + ‖y‖), including zero signals. The squared Gram inequalities used by the all-drive experiment yield upper and lower comparisons by the triangle and parallelogram laws. Under the all-drive upper inequality and independently allowed bounded errors on each query, `common_oracle` constructs a common response function on the entire drive set. Even a safe deterministic procedure given access to this whole function must abstain there if the two model labels differ.
- **Collision.lean** applies the Banach fixed point theorem to a closed ball in a complete real normed space. Given the exact quadratic expansion of v − F(c + Tv), a linear bound q, residual b, bilinear bound K and radius r > 0, `validated_root` proves existence of an exact zero F(c + Tv) = 0 with ‖v‖ ≤ r whenever b/r + q + Kr < 1 and q + 2Kr < 1. Separate lemmas combine the row bounds into K = kαγ and prove that the admittance bounds imply an impedance in [1/2000, 1/2]. The numeric matrix bounds, the identification of the modeled residual with the expansion and the 120 individual test cases are checked outside Lean.

For two same-length lists of bands, `common_iff` gives the first common extra integer slack q at which they share any observation. It equals the maximum across coordinates of ceil(max(0, |c−d|−r−s)/2), with empty maximum zero. Length mismatch precludes sharing. At and above this value, distinct labels force every deterministic rule safe on these boxes to abstain at some common observation. For a reportable row, `uniform_iff` proves the converse. A report is guaranteed at every observation in the row exactly when q lies strictly below the threshold for every unlike row of equal length. Overlap of outer boxes alone does not prove physical overlap.

## Scope of the stack and all-drive checks

The strip theorem assumes the supplied physical mixture and directional bounds for every strip assigned to the true site. The number of channels and corners is arbitrary. The theorem concerns exact integers. Computing specific numerical witnesses, ensuring fixed-width operations do not overflow, and connecting a graph or continuum model to the analytic premises are separate checks. In particular, the independent verification scripts for the 97-state coupon and the head operator tables do not run inside the Lean kernel. Failure to separate two outer strips is not a proof of physical ambiguity.

For the all-drive result let x and y be two responses under one drive. If S²‖x−y‖² ≤ U²‖x+y‖² holds for every drive, relative radius U/S suffices for a common oracle. If for one drive L²(‖x+y‖²+‖x−y‖²) ≤ S²‖x−y‖² and the sum of the two response norms is nonzero, the critical radius is at least L/S. Here S is positive and L and U are nonnegative. These claims concern errors bounded relative to the chosen observation norm. Extra assumptions tying errors across drives can invalidate the common-oracle construction.

## Recheck

With the pinned Lean 4.19.0 toolchain, Python 3 and network access to the Mathlib v4.19.0 dependencies, run from this folder.

```sh
lake update
lake exe cache get Mathlib.Topology.MetricSpace.Contracting Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env python3 check.py
```

The recorded run used `python3 check.py` directly with pinned compiled libraries on LEAN_PATH. If only Lean is available, use `python3 check.py --core` to check Decision.lean and the reader tests. The package omits the toolchain and compiled dependencies.

## Run the exact decision example

```sh
lean -o Decision.olean Decision.lean
LEAN_PATH=. lean --run Run.lean example.txt
```

The first line contains nonnegative integer slack q. The next line has a nonempty space-separated vector of signed integer observations. Each remaining line starts with H, I, or O for other, followed by the six integers cx rx cy ry cz rz describing a location box. O may replace the six integers with a dash. Finish the line with one center and nonnegative radius pair for each measurement. The example reports BOX_H with two surviving rows and prints their two location boxes. Changing the first line from 1 to 4 produces INDETERMINATE with three survivors. The parser is for evidence replay, without a timing guarantee.

## What must be checked separately

The Lean proofs do not derive the model identities from a continuum PDE, establish numerical enclosures, guarantee the true labeled row exists, map physical states to diagnoses, or prove a statistical SNR is a deterministic bound. The optional other class must enclose any relevant mimics. If a possibility is absent from the supplied rows, an apparently unanimous answer can be wrong. The proofs do not validate the text parser, the Lean compiler, Python code, hardware, solver, ADC calibration or correspondence of any scan with the hypotheses.

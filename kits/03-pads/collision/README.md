# Matched contact histories for six opposite-contrast pairs

## Main result

For each of six pairs of **finite, positive, dyadic electrode models**, there exist two histories of *real, positive, scalar, per-pad* specific contact impedances in [0.0005, 0.5] Ω m² with **identical mean-zero raw electrode voltages** on all 20 electrodes, for all ten drives at both frequencies. Consequently every passive voltage difference also agrees. This is a computer-assisted finite-dimensional existence proof. The inverse search is used solely to propose centers. See the separate proof below for how the residual, nonlinear remainder, and contact range are checked.

All pairs use shape 0 of the companion synthetic experiment. H and I have contrasting conductivity spectra. The states are matched at 10, 20 and 30 mL in both the deep and superficial placements. Each pair has its own histories. Each frequency and each drive may have different contacts. The deep 10 mL example only needs contacts inside the smaller interval [0.00183, 0.00633] Ω m². These are feasible adversarial histories under independent drift. Neither monotone drift nor a minimum spread of 100× per acquisition is imposed. Real positive contacts are a subset of the arbitrary passive complex class.

The proof covers the integer-defined models supplied here. It does not bound the error of reducing the continuum problem to those models. The labels refer to assigned material properties only. The argument makes no claim about cases with contacts shared across drives, arbitrary extra drives, simultaneous acquisition, causal dispersion models or independently measured contacts. An exact ambiguous record forces abstention by any sound classifier whose model contains both possibilities. It does not imply a population frequency of ambiguous records.

## Observed margins

All 120 contraction tests passed. The largest self-map ratio was 0.542617 and the largest Lipschitz upper bound was 0.085131, rounded upward. Both occur at superficial 20 mL, 10 kHz, drive index 2. The relative admittance correction was bounded by 4.65 × 10⁻⁹ across the entire set. At 10 mL deep the bound was 8.21 × 10⁻¹⁰.

The standard floating-point regeneration gave H/I raw gaps below 1.06 × 10⁻¹⁵ V per electrode. Replaying the same contacts on the finer mesh yielded the following separate whole-transcript overlap thresholds.

| Placement | mL | Raw | Passive differences |
|---|---:|---:|---:|
| Deep | 10 | 0.00006228 | 0.00014363 |
| Deep | 20 | 0.00012662 | 0.00029010 |
| Deep | 30 | 0.00020179 | 0.00045905 |
| Superficial | 10 | 0.00014146 | 0.00030696 |
| Superficial | 20 | 0.00015934 | 0.00048162 |
| Superficial | 30 | 0.00042100 | 0.00091796 |

All six finer-mesh transcript pairs have intersecting balls at relative radius 0.001 in either separately defined norm. This statement uses one Euclidean budget for the entire raw array or one for the entire passive array. Applying separate budgets per drive changes the conclusion for some pairs. See the per-drive maxima in the replay files. The fine-mesh replay is a sensitivity test of the same solver family.

## Files and checks

- `pairs.npz` is a numerical witness for the original, unrounded finite-element solver on the standard mesh. The first dimension orders deep 10/20/30, then cortical 10/20/30. `z,U` have axes pair, state H/I, frequency, drive, electrode. `Y` ends in 17 passive differences. Units are Ω m², V, V respectively. `pairs.csv` lists solver and residual details. These floating-point witness vectors themselves are approximate.
- `recheck.py` reconstructs the mesh and bulk Schur complements from scratch. It uses the companion solver's complex symmetric linear solve, independently of the real Cholesky search, and compares the standard mesh stiffness and contact data to the dyadic export. It replays the same numerical contacts on a finer mesh without fitting again. `replay.json` and `replay_fine.json` report the Euclidean overlap threshold ‖a−b‖/(‖a‖+‖b‖) for entire transcripts and the maximum of that threshold over individual frequency-drive blocks. Only standard-mesh replay is compared against stored voltages for consistency. The two meshes are numerical checks, with no claimed continuum error enclosure.
- `dyadic.npz` is the full finite model and center data for the exact existence test. `proof.json` gives rounded diagnostic values from all 120 successful checks. Neither floating-point optimization nor these rounded values are used to decide whether the proof passes. `integer_check.py` uses exact rational comparisons and checked integer matrix products. It needs only Python, NumPy and SciPy. It is separate from any Lean proof.
- `audit_arithmetic.py` checks matrix products against arbitrary-precision Python integer arithmetic and repeats the case with least contraction slack. `integer_replay.log` records a rerun with direct signed-integer limb products.

## Reproduction

Run from this directory with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. For any mesh rebuild, first install the adjacent truth solver's requirements. Do not use optimized Python, which disables assertions.

```bash
python integer_check.py --jobs 3
CEM_INTEGER_DOTS=1 python audit_arithmetic.py
python recheck.py
python recheck.py --fine
```

Run `python witness.py`, then `python export.py`, then the verification commands to rebuild everything. The dyadic input file defines the specific finite problem. Different meshing, factorization and rounding choices can change the regenerated arrays. The exact proof can be replayed without regenerating them. Set `CEM_INTEGER_DOTS=1` for the full checker as well to force signed integer dot products throughout the certification step at higher computational cost.

## Search

Eliminating the metal potentials gives the real body matrix A = S + Σ Dⱼ/zⱼ as in the truth solver. Let B have columns of normalized integrated contact basis weights, i be the current vector, u = A⁻¹ B i and X = A⁻¹B, all in a grounded coordinate system. Then the derivative of uncentered metal voltages with respect to zⱼ is

    Xᵀ Dⱼ u / zⱼ² + eⱼ iⱼ / areaⱼ.

The derivative is centered along with the voltages. This provides all 20 contact columns in one factorization. For most cases the log contacts start equal and vary with opposite shifts ±x/2. A Helmert basis drops the common voltage. The 19 by 20 Newton system has one free direction when of full row rank. A scalar interval search along this direction minimizes the infinity norm of the next log ratio. The hard drive for the larger superficial inclusions uses two free contact vectors with bounded equality-constrained optimization and a final least-squares correction. Every candidate undergoes the same direct checks. No global optimum is assumed.

## Exact finite model

Index pairs by r in {0,…,5}, frequencies f in {0,1}, and states by s in {H,I}. The stored `srf` arrays contain upper triangles in NumPy triu order. Divide by 2⁵⁸ and reflect to form Sₛ, a symmetric grounded 581 by 581 Schur matrix. Its parent floating-point approximation retains the 582 pad-support nodes and grounds node 581. The remaining nodes are numbered 0 through 580. The 20 electrode potentials occupy unknowns 581 through 600.

For electrode j, divide `Mj` by 2⁶² to get its contact mass matrix Mⱼ on surface indices `idj`. The exporter reconstructs the integrated mass from the projected contact form and mean weights, symmetrizes, rounds to nearest and adds 1024 integer units to each diagonal. This last term is 2⁻⁵² m² per basis function. Define Wⱼ by the quadratic form (uⱼ−Vⱼ1)ᵀMⱼ(uⱼ−Vⱼ1) with the grounded surface entry fixed to zero. Its nonzero block before grounding is

$$
\begin{pmatrix}
 M_j & -M_j\mathbf{1} \\
 -\mathbf{1}^{T}M_j & \mathbf{1}^{T}M_j\mathbf{1}
\end{pmatrix}.
$$

All Mⱼ are positive definite by fraction-free principal-minor checks. The checker verifies Sₛ positive definite by a separate congruence test below. Thus positive contact admittances give a unique grounded solution. The declared port data are rounded synthetic model coefficients. The rounding and reduction of the parent model are outside the existence proof.

For a specified pair, frequency and drive, let gₛⱼ = Gₛⱼ / 2⁵⁰ from `G`. Write σ_H = +1 and σ_I = −1. Seek real unknowns xₛ containing body and metal voltages, and a shared correction t with 20 entries. The two contact impedances are zₛⱼ = 1/[gₛⱼ(1+σₛ tⱼ)]. The center is xₛ⁰ = Yₛ / 2⁶⁰ from the dyadic archive and t⁰ = 0. Here Y is the complete grounded potential center, distinct from the passive readout in the floating-point archive. The exporter uses one joint Newton correction to produce these centers.

The residual F contains two 601-component blocks

    [diag(Sₛ,0) + Σ gₛⱼ (1+σₛ tⱼ) Wⱼ] xₛ − b/2000,

with b equal to +1 and −1 at the two driven metal entries. Its remaining rows are the H−I differences of each of the first 19 voltages relative to the last electrode, scaled by 2⁻¹⁰, and one chosen component of t. Pinning that component only restricts the existence search. F has 1,222 unknowns and equations. F = 0 implies equality of all centered voltages.

## Exact validation of a zero

All norms here are infinity norms or their induced matrix norms. Let c be the center, J the exact derivative there, T an approximate inverse, and α and γ bounds for the x rows and t rows of T. Let k be the largest row sum over either state of Σ gₛⱼ |Wⱼ|, where absolute values are entrywise. The checker obtains b₀ = ‖F(c)‖ exactly and q ≥ ‖I−JT‖. On the closed radius-ρ ball define Φ(v) = v − F(c+Tv). The sole nonlinear terms are bilinear in t and x. Consequently

    ‖Φ(v)‖ ≤ b₀ + qρ + kαγρ²,
    Lip(Φ) ≤ q + 2kαγρ.

The script verifies b₀/ρ + q + kαγρ < 1 and q + 2kαγρ < 1 by rational comparisons. It also checks 2 ≤ gₛⱼ(1 ± γρ) ≤ 2000 throughout the ball. Banach's fixed point theorem gives v with F(c+Tv) = 0. The admissible corrections are bounded by γρ. Independent contacts allow the 20 roots per pair to be combined into a single indistinguishable measurement sequence. The theorem asserts existence of a nearby exact solution. It does not identify the saved approximate center with that solution.

### Matrix arithmetic

The grounded stiffness numerators have scale 2¹¹² after combining mass and admittance scales. Multiplying by the potential numerators gives scale 2¹⁷². The checker uses Python integer arrays for these products and exact rational factors for the current and voltage rows. State entries are guarded below 2⁶⁰ in magnitude so the four-term voltage differences fit signed 64 bits. Patch indices are checked for bounds and uniqueness, and mass sums are checked before constructing the electrode block.

K = floor(2⁵⁸ J) is computed with exact integer shifts. If the integer inverse candidate is L, then T = L/2²². Put E = floor(KL/2⁴⁰) − 2⁴⁰ I. For N = 1222 the validated upper bound is

    q = (‖E‖ + N)/2⁴⁰ + N max(α,γ)/2⁵⁸.

The first term covers the product truncation and the second covers the entrywise Jacobian truncation. Floating-point inversion proposes L. Only the validated norm matters.

For Sₛ = K₀/2⁵⁸ choose a candidate integer inverse Cholesky factor Z at scale 2²². Compute V = floor(K₀Z/2⁴⁰) and Q = floor(ZᵀV/2⁴⁰). Each entry of Q differs from ZᵀK₀Z/2⁸⁰ by at most 1 + ‖Zᵀ‖/2⁴⁰. The comparison against 2²² I includes that error multiplied by the dimension. Strict norm gap below 2²² makes the exact symmetric congruence positive definite, which forces Z nonsingular and K₀ positive definite.

The product routine uses three signed-high radix-2²⁰ limbs per entry. At inner dimension at most 2048, each limb dot product has sum of absolute products at most 2⁵¹. Every binary64 product and conventional partial sum is therefore exact under ordinary IEEE binary64 multiplication and addition. This assumes classical dot products without reduced-precision or fast matrix multiplication transformations. The direct integer path removes that assumption. At most three such products enter a convolution coefficient, and signed 64-bit carries have ample headroom. Euclidean carry propagation discards two low limbs to implement signed floor. Explicit checks bound the high limb before reconstructing signed 64-bit results. Row sums use arbitrary-precision integers when a width-times-maximum check cannot ensure 64-bit safety.

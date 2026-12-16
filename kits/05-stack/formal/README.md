# Wave propagation and classification proofs

Lean 4.19.0 checked 84 named theorems across eleven modules. The check includes three executable examples. See check.log for the recorded run.

## Rebuild

Use the pinned Lean and Mathlib versions and Python 3. From this folder with Lake and access to the dependencies, run

~~~sh
lake update
lake exe cache get Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Data.Matrix.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env python3 check.py
~~~

The archived check used `python3 check.py` with the pinned libraries already compiled on LEAN_PATH. The toolchain and external libraries are not bundled. The checker compiles from source with warnings treated as errors in a temporary directory. It then imports all eleven modules together and queries dependencies for each theorem. Only propext, Classical.choice and Quot.sound are allowed. Auxiliary proofs use no custom axioms.

## What the theorems cover

**Fractional.lean** provides a sufficient test for the image of a complex disk by a perturbed fractional-linear map. A positive lower denominator bound and an upper residual bound at a proposed center suffice. Validity includes proof that the denominator cannot vanish anywhere in the input disk.

**Image.lean** supplies a two-way proof for the exact nominal image. For |u|≤h, consider y=(au+b)/(cu+d) with Δ=|d|²−h²|c|²>0. The inverse equation has a solution in the disk exactly when |dy−b|≤h|a−cy|. Completing the complex square gives the closed disk centered at (b conjugate(d)−h²a conjugate(c))/Δ with radius h|ad−bc|/Δ. The proof handles a zero determinant, a zero radius and boundary points. The theorem exact_layer translates the input by its prescribed center and gives a Valid witness.

**Chain.lean** verifies enlargement of a nominal image under independent coefficient perturbations, center rounding, and chaining. Theorem fold_safe proves that all denominators encountered by a checked list of layers are nonzero and the terminal complex value is covered. The list order is the application order.

**Acoustic.lean** verifies the tighter correlated bound used for acoustic layers. The acoustic coefficients are 1−(m+q)/2, (m−q)/2, −(m−q)/2 and 1+(m+q)/2. A perturbation changes numerator and denominator by u−v and u+v respectively. For an input disk (X,H), the two changes obey |u|≤U and |v|≤V with U=em(|1−X|+H)/2 and V=eq(|1+X|+H)/2. Given nominal output disk (y,h) and nominal denominator lower bound d₀>U+V, theorem acoustic_layer proves the enlarged radius

    h + ((h+|1−y|)U + (h+|1+y|)V)/(d₀−U−V).

The identity behind pair_perturbation is N+u−v−(D+u+v)w=(1−w)u−(1+w)v for w=N/D. Preserving these signs matters for highly reflective layers. The nominal enclosure is a separate argument, for instance exact_layer.

**Aperture.lean** assumes a normalized main mode e, an operator preserving its span and orthogonal complement, and operator norm at most one. Transmit and receive residuals p and q perpendicular to e contribute exactly the inner product of q with Tp. Its magnitude is at most the product of the two leakage bounds. The module also proves complex instrument error composition, gain multiplication, a ratio bound and conversion of component errors to a disk.

**Patches.lean** assumes a single common complex trace x with AL=x=BR. Under errors eL,eR on complex readings l,r and u,v on coefficients a,b, theorem hidden_trace proves

    |al−br| ≤ u|l| + v|r| + (|a|+u)eL + (|b|+v)eR.

A strict violation rules out that explanation. Passing only avoids the veto. For a ratio X/Y=z, numerator and denominator errors ε and δ, and |Y|≥m>δ, theorem slow_ratio proves a nonzero measured denominator and error at most (ε+δ|z|)/(m−δ). Theorem re_contrast proves a one-sided signed contrast test.

**Overlap.lean** proves exact intersection of two products of complex disks iff every coordinate distance is at most the sum of its two radii. Ties count. When the two radii at coordinate i grow with nonnegative slopes uᵢ and vᵢ having positive sum, the sharp first-contact parameter is the maximum over all coordinates of the center distance minus both initial radii divided by the sum of slopes, clipped below by zero. Theorem sharp_radius takes a maximizing coordinate as input. Independent coordinates are essential. A safe rule must abstain at a common observation when the labels differ. Disk overlap alone cannot prove that two physical stacks produce the same record.

**Decision.lean** provides an executable integer disk membership test, a proof of equivalence with complex membership in the same tick units, and an executable vote on the list of surviving labels. Repeated labels are allowed. No survivor, disagreeing labels and an invalid guard have different statuses. The real-valued filtering specification labelsFor permits an optional gate per leaf. It is a logical specification, separate from a hardware implementation.

**Pipeline.lean** composes a checked layer fold, a modal leakage bound, complex gain and offset uncertainty, measurement noise and final disk rounding. Theorem end_to_end proves that a reported label equals that of each supplied true leaf, assuming its traces satisfy the conditions and its gate passes. A separate theorem uniform_report gives a sufficient geometric separation condition for a positive report.

## Slow-tone channel

**Vertices.lean** proves the finite vertex enclosure for products in any real algebra, including noncommuting complex matrices. Each block is a finite convex mixture with its own nonnegative weights summing to one. AtVertices checks all ordered products obtained by independently choosing one vertex per block. The proof of product_vertices proceeds by induction. With a fixed head vertex, composition of a real linear readout with left multiplication is again a real linear readout on the tail. The weighted average over the first choice preserves both interval endpoints. This applies to any finite number of blocks and any number of vertices per block. The model need not realize all vertex combinations.

Theorem affine_endpoints expresses an affine block on a scalar interval as a mixture of its endpoints with the same residual E held fixed on both. The residual can differ between physical realizations. A bounding computation must enclose it at every endpoint. The product-remainder identity block_remainder is also checked. For 2 × 2 complex matrices, theorems loaded_vertices and loaded_modulus prove bounds for the real part and magnitude of D + Cz from the vertex bounds using |z|≤κ. The magnitude argument uses a real linear test against the conjugate of the resulting complex value.

**Slow.lean** connects these checks to masks 11 and 13. Given a model ratio of magnitude at most 2.48 and a physical discrepancy no greater than 0.045, the physical ratio magnitude is at most 2.525. Each velocity error must be at most 0.012 times the same nonzero transmitted velocity magnitude. The measured denominator then remains nonzero and the induced ratio error is strictly below 0.043. A readout error of 0.001 still leaves total error below the 0.090 allowance. The model intervals [−2.477,−1.452] and [−1.210,−0.560] consequently give disjoint reading intervals [−2.567,−1.362] and [−1.300,−0.470]. The decision cut −1.33 is strictly between these intervals. With a common absolute error allowance, the nearest ideal endpoints first meet at 0.121.

Theorem signed_separation uses two SignedTrace witnesses. It carries the real and modulus vertex checks at |z|≤1/40 through the physical discrepancy, two velocity errors and rounding to the integer endpoints in millionths, giving at least 62,000 ticks of separation. The individual vertex tests, numerical weights, material assumptions and realizability of the velocity accuracy remain external. The theorem does not make an independent claim about other masks.

## External obligations

A model must establish the wave physics, acoustic coefficients, coefficient uncertainties, nominal disk arithmetic and the full covering family of leaves. The aperture theorem needs genuine modal invariance and a contraction. A scattering geometry that mixes modes requires a different bound. The shared trace law for the patch test is an input. Its physical derivation, numerical uniqueness margins, instrument calibration, noise ceilings, fixed-width overflow checks, simulation and any correspondence between device states and labels are outside these proofs. A missing true leaf or an invalid gate can produce a wrong label.

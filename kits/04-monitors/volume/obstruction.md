# Depth codes require a known fault signature

## A finite continuum obstruction

Use the unit square Q and Ω = Q × (0,24). Its lateral wall and unused end areas are insulating. Each electrode lies on one end and has positive area. Each contact impedance is constant on its footprint, finite and passive. Zero impedance means an equipotential trace. For each experiment use the same contacts and balanced terminal currents in the two candidate worlds. They may change between experiments. Assume the weak CEM solutions exist, modulo a common potential. Bulk conductivities are real positive bounded functions of the axial coordinate only, bounded away from zero.

Write T for the current-to-voltage matrix in the zero-mean terminal gauge. For balanced current p, Iₚ denotes the sum of currents at the first end. Use the convention σ∂ₙu = (V−u)/z. Write R = ∫₀²⁴ 1/σ. Let two profiles agree outside [d,24−d] for 0 < d < 12 and set M = ess sup |σ_B−σ_A|/√(σ_A σ_B). For any balanced p and q,

$$
|q^T(T_A-T_B)p - I_p I_q(R_A-R_B)|
\le M e^{-2\pi d}\sqrt{N_A(p)N_B(q)}. \qquad (1)
$$

N bounds the transverse energy. If the two end collars of length 1 have resistivity at most ρ, one choice is

$$
N(p)=\rho\left(\frac13+\frac1{\pi^2}\right)
\sum_{F\in\{0,24\}}\left(\sum_{e\subset F}\frac{|p_e|^2}{|E_e|}
-\left|\sum_{e\subset F}p_e\right|^2\right).
$$

## Proof

**1. Separate the mean.** Write u = m + w, where m is the mean on each unit square and w has zero mean there. Conservation and the insulating wall give σm′ = −Iₚ. The remainder solves the homogeneous conductivity equation in the interior, with zero normal flux on the side wall.

**2. Bound the transverse energy.** Let f on either face equal the desired uniform density pₑ / |Eₑ| on each contact and zero off the contacts, minus its mean over the whole face. Then ∫ f = 0 and its squared norm is the corresponding summand in N. Solve −Δψ = f on Q with Neumann boundary condition and mean zero. The unit-square Poincaré inequality gives ‖∇ψ‖ ≤ ‖f‖/π. With t measured inward along the collar, take the trial flux

$$
j=(\nabla\psi, -(1-t)f),\qquad 0<t<1.
$$

It is divergence free with outward trace f and zero normal flux at t=1. Extend it by zero and sum over both collars. Its weighted squared norm ∫ |j|²/σ is at most N(p).

Eliminate the metal voltages using Vₑ = meanₑ u + zₑ pₑ / |Eₑ|. Test the body weak equation by w. There are no mean-field cross terms. On a shunt, w is constant on that pad and is a valid test. For nonzero contact impedance the extra left-hand term is the integral of |w−meanₑ w|² divided by zₑ, with nonnegative real part. The right side is the pairing of f against the conjugated w on the two faces. Integration by parts gives

$$
E(0)=\int_\Omega\sigma|\nabla w|^2
\le\Re\int_\Omega j\cdot\nabla\bar w
\le\sqrt{N(p)E(0)}.
$$

**3. Attenuation into the interior.** Let E(t) denote the same transverse energy integrated over Q × (t,24−t). It is absolutely continuous. Integration by parts expresses E(t) as the real part of the two outward normal flux pairings with w at the cut planes. For almost every t and each cut plane F, the absolute value of that pairing is at most

$$
\sigma\|w\|_{L^2(F)}\|\partial_n w\|_{L^2(F)}
\le\frac{\sigma}{2\pi}
\big(\|\nabla_Q w\|_{L^2(F)}^2+\|\partial_n w\|_{L^2(F)}^2\big).
$$

Use the zero-mean Poincaré inequality and the arithmetic-geometric mean bound. For weak solutions use axial cutoff functions times w and take Lebesgue-point limits. Summation gives 2π E(t) ≤ −E′(t). Thus E(d) ≤ exp(−2πd) E(0).

**4. Compare the bodies.** Use the solution for world B under q as a bilinear test in world A under p, and conversely. Symmetry of the bilinear form gives reciprocity even for complex contact impedances. Electrode terms cancel. The resulting transfer difference is the volume integral of (σ_B−σ_A)∇u_A·∇u_B. The mean gradients contribute IₚI_q(R_A−R_B). Both mixed terms vanish by zero section mean. The energy bounds from step 3 and Cauchy–Schwarz on the remaining transverse product prove (1).

## Consequences

With footprints at least 3/32 of a unit end and ρ ≤ 1.05, N(p) ≤ 4.869‖p‖². Unit force or sense pairs give N < 8.824. In each example only the interior changes. The two profiles have equal integrated resistances. Entries are resistivities on [6,10], [10,14], [14,18]. All other parameters coincide.

| Reference | Alternative | Effect |
|---|---|---|
| (1, 1, 1) | (1.5, 1, 0.5) | Two changes can appear intact. |
| (4, 1, 1) | (1, 4, 1) | Identical excess resistance can shift in depth. |
| (1, 1, 7) | (4, 1, 4) | Two losses can appear to be one larger loss. |

All have M ≤ 1.5, d = 6, and exp(−12π) ≈ 4.2412 × 10⁻¹⁷. The operator norm of the full balanced terminal difference is below 3.10 × 10⁻¹⁶ since q may be chosen as the conjugate of any balanced unit vector. The entrywise bound for the two-port force/sense matrix Z is 5.62 × 10⁻¹⁶. These are absolute normalized resistance bounds.

For input resistance H = 100000, loaded voltage per unit force current is Y = Z₂₁/(1+Z₂₂/H), with |1+Z₂₂/H| ≥ 1 by passivity. The single-body disjoint transfer differs from its axial value by at most √(N(p)N(q)). Indeed the remainder pairs the trial flux for q with the transverse gradient for p. Thus |Z₂₁| < 72 here. Consequently |ΔY| ≤ |ΔZ₂₁| + 72|ΔZ₂₂|/H < 5.63 × 10⁻¹⁶. With |z| ≤ 100, the same flux argument including the explicit series contact terms gives |Z₂₂| < 2250. Hence |Y| ≥ (22−8.824)/1.0225 > 12.8. A common midpoint needs relative error below 2.2 × 10⁻¹⁷ on each loaded measurement. The bound alone does not imply exact equality at zero noise.

There is an **exact** ambiguity in the transverse mirrorLo and mirrorHi examples. Reflection y ↦ 1−y maps one profile onto the other and fixes each electrode as a set for the chosen symmetric masks. The CEM weak form is invariant under this isometry. Every electrode response agrees for every drive.

Differences near machine precision cannot confirm these analytic estimates. The numerical comparisons are implementation checks. Other readout normalizations, lateral access, a new modality or a change of admissible fault mechanisms require fresh analysis.

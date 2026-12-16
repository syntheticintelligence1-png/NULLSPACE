# Adaptive feedback checks

Lean 4.19.0 and Mathlib v4.19.0. These three modules are independent of
the seven modules in the other directory. From here, with elan installed,
use the following commands.

~~~bash
lake update
lake exe cache get
lake env python3 build.py
~~~

The recorded run used the pinned binaries and a prepared Mathlib cache
on LEAN_PATH, then python3 build.py. The script compiles all three modules
and checks the dependencies of twenty-six statements after a joint import.

## Gain.lean

The inputs are real h in (0,1], s in [0,S], ω in [0,1] and ε ≥ 0.
Write β = h³/(h+s), U = ε + ωβ and V = ε + ωβ².

One lemma proves ωβ(ε + ωβ + β + h³) ≤ (3+S)V. The main estimate
takes nonnegative body distance ρ, self-term discrepancies Dᵢ ≥ 0 and
passive predictions pᵢ. The following are the analytic hypotheses, with
a,b ≥ 0 and c > 0.

- Dᵢ ≤ a(U + ρ + h³Dᵢ) for every selected drive.
- pᵢ ≤ b(V + h²ρ + h³Dᵢ) for every selected drive.
- At least one selected drive achieves pᵢ ≥ cρ.
- a h³ ≤ 1/2 and b(1+2a)h² ≤ c/2.

Adaptive.Regime.Constants.gain proves ρ ≤ C V and Dᵢ ≤ 2a(1+C)U
for C = 2b(1+2a(1+S))/c. The module checks V ≤ ε + ω h⁶/s² when
s is positive, and V = ε + ω h⁴ when s is zero. It does not establish
the PDE assumptions, the pilot construction, or the existence of
suitable currents.

## Transcript.lean

A deterministic policy chooses its next drive from the entire history
of drives and outputs. A response relation can include meter errors.
The model keeps an explicit list of contacts for each body. Histories
are stored in reverse chronological order.

Adaptive.same_history assumes one fixed pair of bodies for which each
possible drive has a common admissible output. For every deterministic
policy and finite horizon it constructs an identical transcript attainable
under each of the two bodies. Adaptive.worst_error gives a lower bound of
half the body distance for the larger decoding error. Adaptive.relative_history
verifies drift for contacts constrained to a common per-body multiplicative
box [(1−ω)b,b], coordinate by coordinate.

The common-pair premise is stronger than the existence of an ambiguous
pair for every preassigned finite list of drives. The last three theorems
give a finite counterexample to this implication. A system of four states
and three binary queries has an ambiguity for every fixed pair of queries.
A policy that uses the first output to select the second query identifies
all four states. The module does not assert a physical adaptive lower bound.

## AlgebraicFit.lean

The unknown x lies in a metric space with no diameter bound, so it may
include unrestricted self terms. The leading map f has global lower gain
c > 0. The remainder e has Lipschitz constant L ≥ 0 and norm at most B.
A single observation y is within ε of f(x) + e(x) in a normed additive
group. For all targets z an oracle fit(z) returns a state whose residual
against z under f is at most t ≥ 0 above that of every competitor.

Set x₀ = fit(y) and xₙ₊₁ = fit(y − e(xₙ)). For Dₙ = dist(xₙ,x) the
module proves c D₀ ≤ 2(B + ε) + t and c Dₙ₊₁ ≤ 2L Dₙ + 2ε + t.
When 2L < c, write q = 2L/c and R = (2ε + t)/(c − 2L).

- Adaptive.AlgebraicFit.centered gives Dₙ − R ≤ qⁿ(D₀ − R).
- Adaptive.AlgebraicFit.bound gives Dₙ ≤ qⁿ D₀ + R.
- Adaptive.AlgebraicFit.uniform replaces D₀ on the right by (2(B + ε) + t)/c.
- Adaptive.AlgebraicFit.eventual gives one iteration threshold for all
  admissible x and y beyond which Dₙ < R + δ, for any δ > 0.
- Adaptive.AlgebraicFit.exact_limit proves convergence to x when ε = t = 0.

The estimates require neither uniqueness nor continuity of the oracle.
They assume the oracle and the analytic bounds. The module does not
implement a global optimization algorithm or assert that the noisy
iterates converge to a single state.

## Four passive electrodes in Gain.lean

The last five checks use T = ε + ωhβ². Write ρ for the body distance,
Dᵢ for the largest discrepancy in the two primary contact coordinates,
Pᵢ for the largest in all four and yᵢ for the point response. Assume
a,b ≥ 0, c > 0 and the three estimates below on every chosen drive.

- hβDᵢ ≤ a(ε + ρ + ωh²β).
- Pᵢ ≤ a(ρ + ε + ω).
- yᵢ ≤ b(T + h²ρ + β²Dᵢ + hβ²Pᵢ).

The theorems primary and helpers bound each of the last two contact
terms by a(T + hρ). Assuming a witness yᵢ ≥ cρ and b(1+2a)h ≤ c/2,
four_gain proves ρ ≤ 2b(1+2a)T/c. The remaining two theorems prove
T ≤ ε + ωh⁷/s² at a positive floor and T = ε + ωh⁵ at zero floor.
The inequalities are formal. The measurements giving the three
hypotheses, their estimates and the matching lower bounds are analytical.

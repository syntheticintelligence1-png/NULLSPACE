import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passive contact bounds in a complex inner product space

The algebra begins after eliminating the body solve. The normalized
contact equation and accretivity are assumptions, not FEM error estimates.
-/

namespace Triage

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem passive_identity {x t b : E} (solve : b = x + t) :
    ‖(2 : ℂ) • x - b‖ ^ 2 + 4 * (⟪x, t⟫_ℂ).re = ‖b‖ ^ 2 := by
  have h : (2 : ℂ) • x - b = x - t := by
    rw [solve, two_smul, add_sub_add_left_eq_sub]
  rw [h, solve, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
  change ‖x‖ ^ 2 - 2 * (⟪x, t⟫_ℂ).re + ‖t‖ ^ 2 + 4 * (⟪x, t⟫_ℂ).re =
    ‖x‖ ^ 2 + 2 * (⟪x, t⟫_ℂ).re + ‖t‖ ^ 2
  ring

theorem passive_contraction {x t b : E} (solve : b = x + t)
    (passive : 0 ≤ (⟪x, t⟫_ℂ).re) : ‖(2 : ℂ) • x - b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  linarith only [passive_identity solve, passive]

theorem passive_transfer (a : E) {x t b : E} (solve : b = x + t)
    (passive : 0 ≤ (⟪x, t⟫_ℂ).re) :
    ‖⟪a, (2 : ℂ) • x - b⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have cs := norm_inner_le_norm (𝕜 := ℂ) a ((2 : ℂ) • x - b)
  have h := pow_le_pow_left₀ (norm_nonneg _) cs 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (passive_contraction solve passive) (sq_nonneg _))

/-- U − L is a Gram factor, Eobs is the normalized passive response.
This is a disk in complex transfer space centered at (U + L)/2. -/
theorem contact_disk {a b x t : E} {U L Eobs : ℂ}
    (solve : b = x + t) (passive : 0 ≤ (⟪x, t⟫_ℂ).re)
    (gram : U - L = ⟪a, b⟫_ℂ) (model : Eobs = U - ⟪a, x⟫_ℂ) :
    ‖Eobs - (U + L) / 2‖ ^ 2 ≤ (‖a‖ ^ 2 * ‖b‖ ^ 2) / 4 := by
  have iden : ⟪a, (2 : ℂ) • x - b⟫_ℂ = (-2 : ℂ) * (Eobs - (U + L) / 2) := by
    rw [inner_sub_right, inner_smul_right, ← gram, model]
    ring
  have h := passive_transfer a solve passive
  rw [iden, norm_mul, norm_neg, Complex.norm_ofNat, mul_pow] at h
  linarith only [h]

end Triage

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-drive indistinguishability for deterministic norm-bounded errors

The scaled upper premise corresponds to a positive semidefinite test
on the sum and difference Gramians. The scaled lower premise needs
only one witness drive. Matrix arithmetic is external to this module.
-/

namespace Triage

section Intersect
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact relative-error overlap in a normed space, including zero signals. -/
theorem relative_overlap (x y : E) (r : ℝ) (hr : 0 ≤ r) :
    (∃ z : E, ‖z - x‖ ≤ r * ‖x‖ ∧ ‖z - y‖ ≤ r * ‖y‖) ↔
        ‖x - y‖ ≤ r * (‖x‖ + ‖y‖) := by
  constructor
  · rintro ⟨z, hx, hy⟩
    have t := norm_sub_le (z - y) (z - x)
    rw [sub_sub_sub_cancel_left] at t
    linarith only [hx,hy,t]
  · intro h
    by_cases hd : ‖x‖ + ‖y‖ = 0
    · have hxy : x = y := by
        apply sub_eq_zero.mp
        apply norm_le_zero_iff.mp
        rw [hd, mul_zero] at h
        exact h
      subst y
      exact ⟨x, by simp [mul_nonneg hr (norm_nonneg x)]⟩
    have hp : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hd)
    let a := ‖x‖ / (‖x‖ + ‖y‖)
    let b := ‖y‖ / (‖x‖ + ‖y‖)
    have hab : a + b = 1 := by
      unfold a b
      rw [← add_div, div_self hd]
    have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hp.le
    have hb : 0 ≤ b := div_nonneg (norm_nonneg _) hp.le
    have hx : a * (‖x‖ + ‖y‖) = ‖x‖ := div_mul_cancel₀ _ hd
    have hy : b * (‖x‖ + ‖y‖) = ‖y‖ := div_mul_cancel₀ _ hd
    refine ⟨x + a • (y - x), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev]
      calc
        _ ≤ a * (r * (‖x‖ + ‖y‖)) := mul_le_mul_of_nonneg_left h ha
        _ = _ := by rw [mul_left_comm, hx]
    · have iden : x + a • (y - x) - y = b • (x - y) := by
        rw [add_sub_right_comm, ← neg_sub x y, smul_neg, ← sub_eq_add_neg]
        have hb' : b = 1 - a := by linarith only [hab]
        rw [hb', sub_smul, one_smul]
      rw [iden, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      calc
        _ ≤ b * (r * (‖x‖ + ‖y‖)) := mul_le_mul_of_nonneg_left h hb
        _ = _ := by rw [mul_left_comm, hy]

theorem gram_upper {x y : E} {U S : ℝ} (hu : 0 ≤ U) (hs : 0 < S)
    (upper : S^2 * ‖x - y‖^2 ≤ U^2 * ‖x + y‖^2) :
    ∃ z : E, ‖z - x‖ ≤ U/S * ‖x‖ ∧ ‖z - y‖ ≤ U/S * ‖y‖ := by
  apply (relative_overlap x y _ (div_nonneg hu hs.le)).mpr
  rw [← mul_div_right_comm, le_div_iff₀ hs, mul_comm _ S]
  have h := (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg (x-y)))
      (mul_nonneg hu (norm_nonneg (x+y)))).mp (by rw [mul_pow,mul_pow]; exact upper)
  exact h.trans (mul_le_mul_of_nonneg_left (norm_add_le x y) hu)

/-- A decision procedure can query the entire noisy response function.
This includes adaptive procedures whose actions depend only on past replies.
With independent bounded error per drive, a common oracle forces abstention. -/
theorem common_oracle {D L : Type*} {F G : D → E} {a b : L}
    {U S : ℝ} (hu : 0 ≤ U) (hs : 0 < S) (different : a ≠ b)
    (upper : ∀ d, S^2 * ‖F d - G d‖^2 ≤ U^2 * ‖F d + G d‖^2) :
    ∃ z : D → E, (∀ d, ‖z d - F d‖ ≤ U/S * ‖F d‖) ∧
      (∀ d, ‖z d - G d‖ ≤ U/S * ‖G d‖) ∧
      ∀ decide : (D → E) → Option L,
      (∀ w l, (∀ d, ‖w d - F d‖ ≤ U/S * ‖F d‖) → decide w = some l → l = a) →
      (∀ w l, (∀ d, ‖w d - G d‖ ≤ U/S * ‖G d‖) → decide w = some l → l = b) →
      decide z = none := by
  have both := fun d => gram_upper hu hs (upper d)
  let z := fun d => Classical.choose (both d)
  have hz := fun d => Classical.choose_spec (both d)
  have hF : ∀ d, ‖z d - F d‖ ≤ U/S * ‖F d‖ := fun d => (hz d).1
  have hG : ∀ d, ‖z d - G d‖ ≤ U/S * ‖G d‖ := fun d => (hz d).2
  refine ⟨z,hF,hG,?_⟩
  intro decide safeF safeG
  cases h : decide z with
  | none => rfl
  | some l => exact (different ((safeF z l hF h).symm.trans (safeG z l hG h))).elim
end Intersect

/-- The parallelogram estimate yields a lower bound on the true relative
separation for one proposed complex drive, written without ratio singularities. -/
theorem gram_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} {L S : ℝ} (hl : 0 ≤ L) (hs : 0 < S)
    (lower : L^2 * (‖x + y‖^2 + ‖x - y‖^2) ≤ S^2 * ‖x - y‖^2) :
    L/S * (‖x‖ + ‖y‖) ≤ ‖x - y‖ := by
  have h : (‖x‖ + ‖y‖)^2 ≤ ‖x + y‖^2 + ‖x - y‖^2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
    linarith only [sq_nonneg (‖x‖ - ‖y‖)]
  rw [← mul_div_right_comm, div_le_iff₀ hs, mul_comm _ S]
  apply (sq_le_sq₀ (mul_nonneg hl (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg hs.le (norm_nonneg _))).mp
  rw [mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans lower

end Triage

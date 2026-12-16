import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational transfer bound for a fixed real bulk conductor

Use energy coordinates, so uniform-flux trials are scaled by σ^(-1/2)
and gradients by σ^(1/2). The actual solution gradient may be complex.
The input equalities express weak testing against pad-constant trials.
-/
namespace Industrial
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem complement_contracts {b x t : E} (solve : b = x + t)
    (passive : 0 ≤ (⟪x,t⟫_ℂ).re) : ‖t‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  rw [solve, norm_add_sq (𝕜 := ℂ)]
  change ‖t‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * (⟪x,t⟫_ℂ).re + ‖t‖ ^ 2
  linarith only [sq_nonneg ‖x‖,passive]

theorem normalized_transfer {a b x t : E} {U L V : ℂ} {F S : ℝ}
    (solve : b = x + t) (passive : 0 ≤ (⟪x,t⟫_ℂ).re)
    (gram : U - L = ⟪a,b⟫_ℂ) (response : V = U - ⟪a,x⟫_ℂ)
    (force : ‖b‖^2 ≤ F) (sense : ‖a‖^2 ≤ S) :
    ‖V - L‖ ≤ Real.sqrt (S * F) := by
  have iden : V - L = ⟪a,t⟫_ℂ := by
    rw [solve, inner_add_right] at gram
    rw [response, sub_right_comm, gram]
    ring
  apply Real.le_sqrt_of_sq_le
  rw [iden]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) a t) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul sense ((complement_contracts solve passive).trans force)
    (sq_nonneg _) ((sq_nonneg _).trans sense)

/-- Weak testing identities and passivity, including the right flux pairing.
The boundary series term must have been removed, e.g. by disjoint sensing. -/
structure Trial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  ji : E
  jq : E
  vi : E
  vq : E
  s : E
  testForce : ⟪vi, s⟫_ℂ = ⟪vi, ji⟫_ℂ
  testSense : ⟪vq, s⟫_ℂ = ⟪vq, ji⟫_ℂ
  dissipation : ‖s‖^2 ≤ (⟪ji, s⟫_ℂ).re

noncomputable def Trial.L (w : Trial E) : ℂ :=
  ⟪w.jq,w.vi⟫_ℂ + ⟪w.vq,w.ji⟫_ℂ - ⟪w.vq,w.vi⟫_ℂ

noncomputable def Trial.V (w : Trial E) : ℂ := ⟪w.jq,w.s⟫_ℂ

theorem field_passive (w : Trial E) :
    0 ≤ (⟪w.ji - w.s,w.s - w.vi⟫_ℂ).re := by
  have he : ⟪w.s,w.vi⟫_ℂ = ⟪w.ji,w.vi⟫_ℂ := by
    rw [← inner_conj_symm (𝕜:=ℂ) w.s w.vi, ← inner_conj_symm (𝕜:=ℂ) w.ji w.vi, w.testForce]
  have hs : (⟪w.s,w.s⟫_ℂ).re = ‖w.s‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w.s
  rw [inner_sub_left,inner_sub_right,inner_sub_right, he]
  simp only [Complex.sub_re, hs]
  linarith only [w.dissipation]

theorem field_transfer (w : Trial E) {S F : ℝ}
    (force : ‖w.ji - w.vi‖^2 ≤ F) (sense : ‖w.jq - w.vq‖^2 ≤ S) :
    ‖w.V - w.L‖ ≤ Real.sqrt (S * F) := by
  refine normalized_transfer (U := ⟪w.jq,w.ji⟫_ℂ)
    (sub_add_sub_cancel w.ji w.s w.vi).symm (field_passive w) ?_ ?_ force sense
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, Trial.L]
    ring
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, w.testSense, Trial.V]
    ring

theorem transfer_radius (w : Trial E) {S F d r : ℝ}
    (force : ‖w.ji - w.vi‖^2 ≤ F) (sense : ‖w.jq - w.vq‖^2 ≤ S)
    (radius : S * F ≤ d^2) (hd : 0 ≤ d) (nominal : w.L = (r : ℂ)) :
    ‖w.V - (r : ℂ)‖ ≤ d := by
  rw [← nominal]
  exact (field_transfer w force sense).trans (Real.sqrt_le_iff.mpr ⟨hd,radius⟩)

end Industrial

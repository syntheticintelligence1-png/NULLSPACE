import Fractional
/-! The closed image disk, including the constant-map case. -/
namespace Wave
open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
theorem circle_identity (a b c d y : ℂ) (h : ℝ) :
    ‖↑(‖d‖^2-h^2*‖c‖^2)*y - (b*conj d-↑(h^2)*a*conj c)‖^2 - (h*‖a*d-b*c‖)^2 =
    (‖d‖^2-h^2*‖c‖^2) * (‖d*y-b‖^2 - h^2*‖a-c*y‖^2) := by
  simp only [mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im]
  ring

theorem no_pole {c d u : ℂ} {h : ℝ} (inside : ‖u‖ ≤ h)
    (positive : 0 < ‖d‖^2-h^2*‖c‖^2) : c*u+d ≠ 0 := by
  intro hp
  have he : ‖d‖ ≤ h * ‖c‖ := by
    have heq : d = -(c*u) := by rw [eq_neg_iff_add_eq_zero]; exact (add_comm _ _).trans hp
    rw [heq,norm_neg,norm_mul,mul_comm h]
    exact mul_le_mul_of_nonneg_left inside (norm_nonneg _)
  have z := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow] at z
  linarith only [positive,z]

theorem linear_preimage {a b : ℂ} {h : ℝ} (hp : 0 ≤ h) :
    (∃ u : ℂ, ‖u‖ ≤ h ∧ a*u = b) ↔ ‖b‖ ≤ h * ‖a‖ := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [norm_mul,mul_comm h]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  · intro h1
    by_cases ha : a = 0
    · rw [ha,norm_zero,mul_zero] at h1
      exact ⟨0,by simpa using hp,by simp [norm_le_zero_iff.mp h1]⟩
    · have ap := norm_pos_iff.mpr ha
      exact ⟨b/a,by rw [norm_div,div_le_iff₀ ap]; exact h1,by rw [mul_comm,div_mul_cancel₀ _ ha]⟩

theorem image_preimage {a b c d y : ℂ} {h : ℝ} (hp : 0 ≤ h)
    (positive : 0 < ‖d‖^2-h^2*‖c‖^2) :
    (∃ u : ℂ, ‖u‖ ≤ h ∧ (a*u+b)/(c*u+d) = y) ↔ ‖d*y-b‖ ≤ h*‖a-c*y‖ := by
  rw [← linear_preimage hp]
  apply exists_congr
  intro u
  apply and_congr_right
  intro inside
  rw [div_eq_iff (no_pole inside positive)]
  constructor
  · intro eq
    calc
      _ = (a*u+b) - c*u*y - b := by ring
      _ = _ := by rw [eq]; ring
  · intro eq
    calc
      _ = (a-c*y)*u + c*u*y + b := by ring
      _ = _ := by rw [eq]; ring

end Wave

namespace Wave
open scoped ComplexConjugate

theorem circle_criterion {a b c d y q : ℂ} {h Δ : ℝ} (hp : 0 ≤ h)
    (positive : 0 < Δ) (width : Δ = ‖d‖^2-h^2*‖c‖^2)
    (center : q = b*conj d - ↑(h^2)*a*conj c) :
    ‖d*y-b‖ ≤ h*‖a-c*y‖ ↔ ‖y - q/↑Δ‖ ≤ h*‖a*d-b*c‖ / Δ := by
  have nz : (Δ:ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  have eq : y-q/↑Δ = (↑Δ*y-q)/↑Δ := by rw [sub_div,mul_comm, mul_div_cancel_right₀ _ nz]
  have iden := circle_identity a b c d y h
  rw [← width, ← center] at iden
  rw [eq,norm_div,Complex.norm_of_nonneg positive.le, div_le_div_iff_of_pos_right positive,
    ← sq_le_sq₀ (norm_nonneg (d*y-b)) (mul_nonneg hp (norm_nonneg (a-c*y))),
    ← sq_le_sq₀ (norm_nonneg (↑Δ*y-q)) (mul_nonneg hp (norm_nonneg (a*d-b*c))),
    mul_pow h ‖a-c*y‖]
  constructor
  · intro H
    have neg := mul_nonpos_of_nonneg_of_nonpos positive.le (sub_nonpos.mpr H)
    exact sub_nonpos.mp (iden.trans_le neg)
  · intro H
    have neg := iden.symm.trans_le (sub_nonpos.mpr H)
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_right neg positive

theorem exact_disk {a b c d y q : ℂ} {h Δ : ℝ} (hp : 0 ≤ h)
    (positive : 0 < Δ) (width : Δ = ‖d‖^2-h^2*‖c‖^2)
    (center : q = b*conj d - ↑(h^2)*a*conj c) :
    (∃ u : ℂ, ‖u‖ ≤ h ∧ (a*u+b)/(c*u+d) = y) ↔ ‖y - q/↑Δ‖ ≤ h*‖a*d-b*c‖ / Δ :=
  (image_preimage hp (width ▸ positive)).trans (circle_criterion hp positive width center)

theorem exact_layer {a b c d p q : ℂ} {h Δ : ℝ} (hp : 0 ≤ h)
    (positive : 0 < Δ) (width : Δ = ‖c*p+d‖^2-h^2*‖c‖^2)
    (center : q = (a*p+b)*conj (c*p+d) - ↑(h^2)*a*conj c) :
    Valid ⟨a,b,c,d⟩ ⟨p,h⟩ ⟨q/↑Δ,h*‖a*d-b*c‖ / Δ⟩ := by
  intro x inside
  have h0 : ‖x-p‖ ≤ h := inside
  have w : 0 < ‖c*p+d‖^2-h^2*‖c‖^2 := width ▸ positive
  constructor
  · have h1 := no_pole h0 w
    rw [show c*(x-p)+(c*p+d)=c*x+d by ring] at h1
    exact h1
  · change ‖(a*x+b)/(c*x+d) - q/↑Δ‖ ≤ h*‖a*d-b*c‖ / Δ
    rw [show a*d-b*c = a*(c*p+d)-(a*p+b)*c by ring]
    apply (exact_disk hp positive width center).mp
    exact ⟨x-p,h0,by ring⟩

end Wave

import Fields

namespace Industrial
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Disk of diameter [0,D] for the self-response minus its trial value. -/
theorem self_disk {b x t : E} {D : ℝ} {e : ℂ} (solve : b = x + t)
    (passive : 0 ≤ (⟪x,t⟫_ℂ).re) (response : e = ⟪b,t⟫_ℂ)
    (defect : ‖b‖^2 ≤ D) : ‖e - ↑(D/2)‖ ≤ D/2 := by
  have he : ‖t‖ ^ 2 ≤ e.re := by
    rw [response, solve, inner_add_left, Complex.add_re]
    have hs : (⟪t,t⟫_ℂ).re = ‖t‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) t
    linarith only [passive, hs]
  have d := (sq_nonneg _).trans defect
  have h : ‖e‖ ^ 2 ≤ D * e.re := by
    conv_lhs => rw [response]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) b t) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul defect he (sq_nonneg _) d
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg d (by norm_num : (0:ℝ) ≤ 2))).mp
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  linarith only [h]

theorem diagonal_disk (w : Trial E) {D : ℝ}
    (j : w.jq = w.ji) (v : w.vq = w.vi) (defect : ‖w.ji - w.vi‖^2 ≤ D) :
    ‖(w.V - w.L) - ↑(D/2)‖ ≤ D/2 := by
  refine self_disk (sub_add_sub_cancel w.ji w.s w.vi).symm
    (field_passive w) ?_ defect
  rw [Trial.V, Trial.L, inner_sub_left, inner_sub_right, inner_sub_right, w.testForce, j, v]
  ring

/-- The two disk centers cancel. The maximum radius in the conclusion
is sharp for these independent disks, allowing endpoints on the real line. -/
theorem polarized {V R ed et : ℂ} {D T : ℝ} (response : V - R = ed - et)
    (common : ‖ed - ↑(D/2)‖ ≤ D/2) (opposite : ‖et - ↑(T/2)‖ ≤ T/2) :
    ‖V - R‖ ≤ max D T := by
  have eq : V - R = (ed - ↑(D/2)) - (et - ↑(T/2)) + ↑(D/2 - T/2 : ℝ) := by
    rw [response,Complex.ofReal_sub]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le_of_le common opposite) le_rfl).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, max_def]
  split
  · rename_i le
    rw [abs_of_nonpos (by linarith only [le] : D/2 - T/2 ≤ 0)]
    linarith
  · rename_i nle
    rw [abs_of_nonneg (by linarith only [nle] : 0 ≤ D/2 - T/2)]
    linarith

theorem field_polarized (w z : Trial E) {D T : ℝ} {V R : ℂ}
    (wj : w.jq = w.ji) (wv : w.vq = w.vi) (wd : ‖w.ji - w.vi‖^2 ≤ D)
    (zj : z.jq = z.ji) (zv : z.vq = z.vi) (zd : ‖z.ji - z.vi‖^2 ≤ T)
    (response : V = w.V - z.V) (nominal : R = w.L - z.L) :
    ‖V - R‖ ≤ max D T := by
  refine polarized ?_ (diagonal_disk w wj wv wd) (diagonal_disk z zj zv zd)
  rw [response,nominal]
  ring

/-- (B(i+q,i+q) − B(i−q,i−q))/4 for a symmetric bilinear form B. -/
theorem reciprocal_identity {a c b d t : ℂ}
    (plus : 4*d = a + b + b + c) (minus : 4*t = a - b - b + c) :
    b = d - t := by
  calc
    b = ((a+b+b+c) - (a-b-b+c))/4 := by ring
    _ = d - t := by rw [← plus,← minus]; ring

theorem polarized_sharp {D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T) :
    ∃ ed et : ℂ, ‖ed - ↑(D/2)‖ ≤ D/2 ∧ ‖et - ↑(T/2)‖ ≤ T/2 ∧
      ‖ed - et‖ = max D T := by
  have l : ∀ d : ℝ, 0 ≤ d → ‖(d : ℂ) - ↑(d/2)‖ ≤ d/2 := by
    intro d h
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have z : ∀ d : ℝ, 0 ≤ d → ‖(0 : ℂ) - ↑(d/2)‖ ≤ d/2 := by
    intro d h
    rw [zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h (by norm_num : (0:ℝ) ≤ 2))]
  rcases le_total D T with h|h
  · exact ⟨0,T,z D hd,l T ht, by rw [zero_sub,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht,max_eq_right h]⟩
  · exact ⟨D,0,l D hd,z T ht, by rw [sub_zero,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hd,max_eq_left h]⟩

end Industrial

namespace Industrial
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem shifted_difference {V vd vt : ℂ} {L U T : ℝ} (response : V = vd - vt)
    (common : ‖vd - ↑((U+L)/2)‖ ≤ (U-L)/2)
    (opposite : ‖vt - ↑(T/2)‖ ≤ T/2) :
    ‖V - ↑((U+(L-T))/2)‖ ≤ (U-(L-T))/2 := by
  have h := norm_sub_le_of_le common opposite
  have iden : V - ↑((U+(L-T))/2) = (vd - ↑((U+L)/2)) - (vt - ↑(T/2)) := by
    rw [response,show (U+(L-T))/2 = (U+L)/2 - T/2 by ring,Complex.ofReal_sub]
    ring
  rw [iden]
  exact h.trans (le_of_eq (by ring))

theorem field_shifted (w z : Trial E) {L U T : ℝ} {V : ℂ}
    (wj : w.jq = w.ji) (wv : w.vq = w.vi) (wd : ‖w.ji - w.vi‖^2 ≤ U-L)
    (zj : z.jq = z.ji) (zv : z.vq = z.vi) (zd : ‖z.ji - z.vi‖^2 ≤ T)
    (response : V = w.V - z.V) (common : w.L = ↑L) (opposite : z.L = 0) :
    ‖V - ↑((U+(L-T))/2)‖ ≤ (U-(L-T))/2 := by
  apply shifted_difference response
  · have h := diagonal_disk w wj wv wd
    rw [common, sub_sub, ← Complex.ofReal_add, show L + (U-L)/2 = (U+L)/2 by ring] at h
    exact h
  · simpa only [opposite,sub_zero] using diagonal_disk z zj zv zd

end Industrial

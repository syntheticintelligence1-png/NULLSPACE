import Chain
namespace Wave

theorem patch_bound {a A l L x : ℂ} {u e : ℝ}
    (condition : A*L = x) (read : ‖l-L‖ ≤ e) (estimate : ‖a-A‖ ≤ u) :
    ‖a*l-x‖ ≤ u*‖l‖ + (‖a‖+u)*e := by
  have h := magnitude ((norm_sub_rev A a).trans_le estimate)
  rw [←condition,show a*l-A*L = (a-A)*l+A*(l-L) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right estimate (norm_nonneg _))
    (mul_le_mul h read (norm_nonneg _) ((norm_nonneg _).trans h))

theorem hidden_trace {a b A B l r L R x : ℂ} {u v eL eR : ℝ}
    (left : A*L=x) (right : B*R=x) (readL : ‖l-L‖ ≤ eL) (readR : ‖r-R‖ ≤ eR)
    (coefL : ‖a-A‖ ≤ u) (coefR : ‖b-B‖ ≤ v) :
    ‖a*l-b*r‖ ≤ u*‖l‖+v*‖r‖+(‖a‖+u)*eL+(‖b‖+v)*eR := by
  have hl := patch_bound left readL coefL
  have hr := patch_bound right readR coefR
  rw [norm_sub_rev] at hr
  exact (triangle _ x _).trans ((add_le_add hl hr).trans (le_of_eq (by ring)))

theorem veto {a b A B l r L R x : ℂ} {u v eL eR : ℝ}
    (left : A*L=x) (right : B*R=x) (readL : ‖l-L‖ ≤ eL) (readR : ‖r-R‖ ≤ eR)
    (coefL : ‖a-A‖ ≤ u) (coefR : ‖b-B‖ ≤ v)
    (failed : u*‖l‖+v*‖r‖+(‖a‖+u)*eL+(‖b‖+v)*eR < ‖a*l-b*r‖) : False :=
  (not_lt_of_ge (hidden_trace left right readL readR coefL coefR)) failed

/-- Ratio to a measured reference, paying its absolute error once. -/
theorem measured_ratio {x X y Y z : ℂ} {ε δ : ℝ}
    (nominal : X = Y*z) (signal : ‖x-X‖ ≤ ε) (reference : ‖y-Y‖ ≤ δ)
    (readable : 0 < ‖y‖) :
    ‖x/y-z‖ ≤ (ε+δ*‖z‖)/‖y‖ := by
  have h : 0 ≤ ε+δ*‖z‖ := add_nonneg ((norm_nonneg _).trans signal)
    (mul_nonneg ((norm_nonneg _).trans reference) (norm_nonneg _))
  exact perturb_output readable le_rfl nominal signal reference
    (le_of_eq (div_mul_cancel₀ _ readable.ne').symm) (div_nonneg h readable.le)

/-- A lower bound on the nominal reference also implies readability. -/
theorem slow_ratio {x X y Y z : ℂ} {ε δ m : ℝ}
    (nominal : X = Y*z) (signal : ‖x-X‖ ≤ ε) (reference : ‖y-Y‖ ≤ δ)
    (floor : m ≤ ‖Y‖) (clear : δ < m) :
    y ≠ 0 ∧ ‖x/y-z‖ ≤ (ε+δ*‖z‖)/(m-δ) := by
  have low : m-δ ≤ ‖y‖ := by
    have h := norm_sub_norm_le Y y
    rw [norm_sub_rev] at h
    linarith only [h,floor,reference]
  have den := sub_pos.mpr clear
  have read := den.trans_le low
  have h : 0 ≤ ε+δ*‖z‖ := add_nonneg ((norm_nonneg _).trans signal)
    (mul_nonneg ((norm_nonneg _).trans reference) (norm_nonneg _))
  exact ⟨norm_pos_iff.mp read, (measured_ratio nominal signal reference read).trans
    (div_le_div₀ h le_rfl den low)⟩

theorem re_contrast {l r L R : ℂ} {a b t : ℝ}
    (left : ‖l-L‖ ≤ a) (right : ‖r-R‖ ≤ b) (margin : t+a+b < L.re-R.re) :
    t < l.re-r.re := by
  have hl : |l.re-L.re| ≤ a := (Complex.abs_re_le_norm _).trans left
  have hr : |r.re-R.re| ≤ b := (Complex.abs_re_le_norm _).trans right
  linarith only [margin,(abs_le.mp hl).1,(abs_le.mp hr).2]

end Wave

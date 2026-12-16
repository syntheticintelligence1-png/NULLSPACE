import Chain
/-! Single-mode acoustic response with transmit and receive leakage. -/
namespace Wave
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mode_identity (T : E →ₗ[ℂ] E) (e p q : E) {z : ℂ}
    (unit : ⟪e,e⟫_ℂ = 1) (eigen : T e = z • e)
    (rx : ⟪q,e⟫_ℂ = 0) (noMix : ⟪e,T p⟫_ℂ = 0) :
    ⟪e+q,T (e+p)⟫_ℂ - z = ⟪q,T p⟫_ℂ := by
  rw [map_add,eigen,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_right,inner_smul_right,unit,noMix,rx]
  ring

theorem aperture (T : E →ₗ[ℂ] E) (e p q : E) {z : ℂ} {tx rx : ℝ}
    (unit : ⟪e,e⟫_ℂ = 1) (eigen : T e = z • e)
    (receive : ⟪q,e⟫_ℂ = 0) (transmit : ⟪e,p⟫_ℂ = 0)
    (invariant : ∀ v, ⟪e,v⟫_ℂ = 0 → ⟪e,T v⟫_ℂ = 0)
    (passive : ∀ v, ‖T v‖ ≤ ‖v‖) (ht : ‖p‖ ≤ tx) (hr : ‖q‖ ≤ rx) :
    ‖⟪e+q,T (e+p)⟫_ℂ - z‖ ≤ tx*rx := by
  rw [mode_identity T e p q unit eigen receive (invariant p transmit), mul_comm tx]
  exact (norm_inner_le_norm (𝕜 := ℂ) q (T p)).trans
    (mul_le_mul hr ((passive p).trans ht) (norm_nonneg _) ((norm_nonneg _).trans hr))

theorem passive_mode (T : E →ₗ[ℂ] E) (e : E) {z : ℂ}
    (unit : ‖e‖ = 1) (eigen : T e = z • e) (passive : ∀ v, ‖T v‖ ≤ ‖v‖) :
    ‖z‖ ≤ 1 := by
  have hi := passive e
  rwa [eigen,norm_smul,unit,mul_one] at hi

theorem receiver {z w g G o O m : ℂ} {r η κ noise : ℝ}
    (signal : ‖w-z‖ ≤ r) (gain : ‖g-G‖ ≤ η) (offset : ‖o-O‖ ≤ κ)
    (readout : ‖m-(g*w+o)‖ ≤ noise) :
    ‖m-(G*z+O)‖ ≤ ‖G‖*r + η*(‖z‖+r) + κ + noise := by
  have h := affine_error signal gain offset
  exact (triangle _ (g*w+o) _).trans ((add_le_add readout h).trans (le_of_eq (add_comm ..)))

theorem bounded_gain {z w g G m : ℂ} {r B η noise : ℝ}
    (signal : ‖w-z‖ ≤ r) (magnitudeBound : ‖w‖ ≤ B) (gain : ‖g-G‖ ≤ η)
    (readout : ‖m-g*w‖ ≤ noise) :
    ‖m-G*z‖ ≤ ‖G‖*r + η*B + noise := by
  have h : ‖g*w-G*z‖ ≤ ‖G‖*r + η*B := by
    rw [show g*w-G*z = G*(w-z) + (g-G)*w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left signal (norm_nonneg _))
      (mul_le_mul gain magnitudeBound (norm_nonneg _) ((norm_nonneg _).trans gain))
  exact (triangle _ (g*w) _).trans ((add_le_add readout h).trans (le_of_eq (add_comm ..)))

theorem product_gain {g h G H : ℂ} {η κ : ℝ} (first : ‖g-G‖ ≤ η) (second : ‖h-H‖ ≤ κ) :
    ‖g*h-G*H‖ ≤ ‖G‖*κ + η*(‖H‖+κ) := by
  simpa using affine_error (b := 0) (B := 0) (v := 0) second first (by simp)

theorem calibration_ratio {g h : ℂ} {η m : ℝ}
    (error : ‖g-h‖ ≤ η) (positive : 0 < m) (floor : m ≤ ‖h‖) :
    ‖g/h - 1‖ ≤ η/m := by
  rw [div_sub' (norm_pos_iff.mp (positive.trans_le floor)),mul_one,norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans error) error positive floor

theorem quadrature_rounding {z w : ℂ} {δ r : ℝ}
    (inPhase : |z.re-w.re| ≤ δ) (quad : |z.im-w.im| ≤ δ)
    (nonneg : 0 ≤ r) (allowance : 2*δ^2 ≤ r^2) : ‖z-w‖ ≤ r := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) inPhase 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) quad 2
  rw [sq_abs] at h1 h2
  apply (sq_le_sq₀ (norm_nonneg _) nonneg).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith only [h1,h2,allowance]

end Wave

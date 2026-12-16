import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy remainder for a perturbed transfer

Work in normalized real energy coordinates. The operator bound, branch
factorization and parasitic error budget are assumptions about the model.
No dimension, grid pitch, or limiting contact regime enters the estimates.
-/

namespace Triage
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem solve_growth (T : E →ₗ[ℝ] E) {x b : E} {η : ℝ}
    (op : ∀ v, ‖T v‖ ≤ η * ‖v‖) (eqn : x + T x = b) :
    (1-η) * ‖x‖ ≤ ‖b‖ := by
  have h := norm_sub_le b (T x)
  rw [← eqn, add_sub_cancel_right, eqn] at h
  linarith only [h, op x]

theorem branch_first {J : Type*} [Fintype J] (g d p q : J → ℝ) {η : ℝ}
    (variation : ∀ i, |d i| ≤ η * g i) :
    |∑ i, d i * p i * q i| ≤ η * ∑ i, g i * |p i| * |q i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (variation i) (abs_nonneg _)) (abs_nonneg _)).trans
      (le_of_eq (by ring))

/-- For x + Tx = b, the correction to x = b - Tb is exactly T(Tx).
No symmetry or power-series convergence argument is required. -/
theorem transfer_remainder (T : E →ₗ[ℝ] E) (a : E) {x b : E} {η : ℝ}
    (pos : 0 ≤ η) (small : η < 1) (op : ∀ v, ‖T v‖ ≤ η * ‖v‖)
    (eqn : x + T x = b) :
    |⟪a,x⟫_ℝ - ⟪a,b⟫_ℝ + ⟪a,T b⟫_ℝ| ≤
       η^2 / (1-η) * ((‖a‖^2 + ‖b‖^2)/2) := by
  have iden : ⟪a,x⟫_ℝ - ⟪a,b⟫_ℝ + ⟪a,T b⟫_ℝ = ⟪a,T (T x)⟫_ℝ := by
    rw [← eqn, map_add, inner_add_right, inner_add_right]
    ring
  have tx2 : ‖T (T x)‖ ≤ η^2 * ‖x‖ := by
    rw [sq, mul_assoc]
    exact (op (T x)).trans (mul_le_mul_of_nonneg_left (op x) pos)
  have amgm : ‖a‖ * ‖b‖ ≤ (‖a‖^2 + ‖b‖^2)/2 := by
    linarith only [sq_nonneg (‖a‖ - ‖b‖)]
  rw [iden]
  refine (abs_real_inner_le_norm a (T (T x))).trans ?_
  refine (mul_le_mul_of_nonneg_left tx2 (norm_nonneg a)).trans ?_
  rw [← mul_div_right_comm, le_div_iff₀ (sub_pos.mpr small)]
  calc
    _ = η^2 * (‖a‖ * ((1-η) * ‖x‖)) := by ring
    _ ≤ η^2 * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (solve_growth T op eqn) (norm_nonneg _))
        (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left amgm (sq_nonneg _)

/-- The component radius in the stack construction, before unit conversion,
interpolation and outward integer rounding. -/
theorem transfer_budget (T : E →ₗ[ℝ] E) (a : E) {x b : E} {η ρ F z : ℝ}
    (pos : 0 ≤ η) (small : η < 1) (op : ∀ v, ‖T v‖ ≤ η * ‖v‖)
    (eqn : x + T x = b) (first : |⟪a,T b⟫_ℝ| ≤ η * F)
    (extra : |z - ⟪a,x⟫_ℝ| ≤ ρ / (1-η) * ((‖a‖^2 + ‖b‖^2)/2)) :
    |z - ⟪a,b⟫_ℝ| ≤ η * F + (η^2 + ρ) / (1-η) * ((‖a‖^2 + ‖b‖^2)/2) := by
  have h := transfer_remainder T a pos small op eqn
  have h' := abs_add_le (⟪a,x⟫_ℝ - ⟪a,b⟫_ℝ + ⟪a,T b⟫_ℝ) (-⟪a,T b⟫_ℝ)
  rw [add_neg_cancel_right, abs_neg] at h'
  refine (abs_sub_le z ⟪a,x⟫_ℝ ⟪a,b⟫_ℝ).trans ?_
  refine (add_le_add extra (h'.trans (add_le_add h first))).trans ?_
  rw [add_div]
  exact le_of_eq (by ring)

/-- The rank-one update coefficient is decreasing on the positive denominator
interval. Endpoint values therefore suffice for an affine response. -/
theorem beta_mono {g p u v : ℝ} (hg : 0 ≤ g) (h : u ≤ v)
    (du : 0 < 1 + (u-1)*p) (dv : 0 < 1 + (v-1)*p) :
    -g*(v-1)/(1+(v-1)*p) ≤ -g*(u-1)/(1+(u-1)*p) := by
  rw [div_le_div_iff₀ dv du]
  linarith only [mul_le_mul_of_nonneg_left h hg]

/-- If the effective via conductance is evaluated on the same side of the
maximum, moving toward the stationary point gives an upper bound. -/
theorem via_eff_bound {g p u v : ℝ} (hg : 0 ≤ g)
    (du : 0 < 1 + (u-1)*p) (dv : 0 < 1 + (v-1)*p)
    (side : 0 ≤ (v-u)*((1-p)^2-u*v*p^2)) :
    g*u/(1+(u-1)*p)^2 ≤ g*v/(1+(v-1)*p)^2 := by
  rw [div_le_div_iff₀ (pow_pos du _) (pow_pos dv _)]
  linarith only [mul_nonneg hg side]

/-- A stronger application includes either endpoint case as well as the
interior peak, expressed directly via the clipped maximizer. -/
theorem via_clipped {g p l u h : ℝ}
    (hg : 0 ≤ g) (hp : 0 < p) (hp' : p < 1)
    (hl : 0 < l) (lo : l ≤ u) (hi : u ≤ h) :
    let v := min h (max l ((1-p)/p))
    g*u/(1+(u-1)*p)^2 ≤ g*v/(1+(v-1)*p)^2 := by
  intro v
  have hv : l ≤ v := le_min (lo.trans hi) (le_max_left ..)
  have d : ∀ t, l ≤ t → 0 < 1+(t-1)*p := by
    intro t ht
    linarith only [hp', mul_pos (hl.trans_le ht) hp]
  apply via_eff_bound hg (d u lo) (d v hv)
  have hv' : 0 ≤ v := hl.le.trans hv
  have hu : 0 ≤ u := hl.le.trans lo
  rcases le_total h ((1-p)/p) with hs | hs
  · have ve : v = h := min_eq_left (hs.trans (le_max_right ..))
    rw [ve]
    apply mul_nonneg (sub_nonneg.mpr hi)
    have hx := (le_div_iff₀ hp).mp hs
    have hy := (mul_le_mul_of_nonneg_right hi hp.le).trans hx
    have hz := mul_le_mul hy hx (mul_nonneg (hu.trans hi) hp.le) (sub_nonneg.mpr hp'.le)
    linarith only [hz]
  · rcases le_total ((1-p)/p) l with ht | ht
    · have ve : v = l := by
        unfold v
        rw [max_eq_left ht, min_eq_right (lo.trans hi)]
      rw [ve]
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lo)
      have hx := (div_le_iff₀ hp).mp ht
      have hy := hx.trans (mul_le_mul_of_nonneg_right lo hp.le)
      have hz := mul_le_mul hy hx (sub_nonneg.mpr hp'.le) (mul_nonneg hu hp.le)
      linarith only [hz]
    · have ve : v = (1-p)/p := by
        unfold v
        rw [max_eq_right ht, min_eq_right hs]
      have vp : v*p = 1-p := by rw [ve, div_mul_cancel₀ _ hp.ne']
      rw [← vp]
      have hz := mul_nonneg (mul_nonneg hv' (sq_nonneg p)) (sq_nonneg (v-u))
      linarith only [hz]

/-- Four corner weights for a bilinear response. The same weights work
for all channels since no weight depends on the coefficients c and d. -/
theorem four_corner {r s : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    let a := (1-r)*(1-s)
    let b := (1-r)*s
    let f := r*(1-s)
    let g := r*s
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ f ∧ 0 ≤ g ∧ a+b+f+g=1 ∧
    ∀ l h u v c d : ℝ,
    ((1-s)*u+s*v)*(c+((1-r)*l+r*h)*d) =
      a*(u*(c+l*d))+b*(v*(c+l*d))+f*(u*(c+h*d))+g*(v*(c+h*d)) := by
  refine ⟨mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr s1),
    mul_nonneg (sub_nonneg.mpr r1) s0, mul_nonneg r0 (sub_nonneg.mpr s1),
    mul_nonneg r0 s0, ?_, ?_⟩
  · ring
  · intros
    ring

/-- A quadratic form evaluated on the perturbed solve has an upper bound
in terms of unperturbed energy. This controls the extra discrepancy budget. -/
theorem energy_growth (T : E →ₗ[ℝ] E) {x b : E} {η : ℝ}
    (small : η < 1) (op : ∀ v, ‖T v‖ ≤ η * ‖v‖) (eqn : x + T x = b) :
    ⟪b,x⟫_ℝ ≤ ‖b‖^2/(1-η) := by
  refine (real_inner_le_norm b x).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr small), sq, mul_assoc, mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left (solve_growth T op eqn) (norm_nonneg _)

end Triage

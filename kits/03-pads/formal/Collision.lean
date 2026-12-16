import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A validated zero under a bilinear remainder

The two strict inequalities are the residual-radius and contraction
tests. The bounds on the operators and the exact expansion are inputs.
-/
namespace Triage
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadratic_difference (B : E →ₗ[ℝ] E →ₗ[ℝ] E) {u v : E} {k r : ℝ}
    (hk : 0 ≤ k) (bound : ∀ x y, ‖B x y‖ ≤ k * ‖x‖ * ‖y‖)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖B u u - B v v‖ ≤ 2 * k * r * ‖u-v‖ := by
  have iden : B u u - B v v = B (u - v) u + B v (u - v) := by
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel]
  rw [iden]
  refine (norm_add_le ..).trans (add_le_add (bound _ _) (bound _ _) |>.trans ?_)
  have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg hk (norm_nonneg (u-v)))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hk) (norm_nonneg (u-v))
  linarith only [h1,h2]

/-- With D = I - JT and k the full bilinear bound after applying T,
the exact root lies in c + T(closedBall 0 r). T need not be invertible. -/
theorem validated_root [CompleteSpace E] (F : E → E) (c : E) (T D : E →ₗ[ℝ] E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E) {k q r b : ℝ} (hk : 0 ≤ k) (hq : 0 ≤ q) (hr : 0 < r)
    (expand : ∀ v, v - F (c + T v) = D v - F c - B v v)
    (residual : ‖F c‖ ≤ b) (linear : ∀ v, ‖D v‖ ≤ q * ‖v‖)
    (bilinear : ∀ u v, ‖B u v‖ ≤ k * ‖u‖ * ‖v‖)
    (self : b/r + q + k*r < 1) (lip : q + 2*(k*r) < 1) :
    ∃ v, ‖v‖ ≤ r ∧ F (c + T v) = 0 := by
  let f : E → E := fun v => v - F (c + T v)
  let s := Metric.closedBall (0 : E) r
  have mem (x : E) : x ∈ s ↔ ‖x‖ ≤ r := by rw [Metric.mem_closedBall, dist_zero_right]
  have maps : Set.MapsTo f s s := by
    intro v hv
    have hv' := (mem v).mp hv
    apply (mem _).mpr
    change ‖v - F (c + T v)‖ ≤ r
    rw [expand]
    refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) (bilinear v v)).trans ?_)
    have hl := (linear v).trans (mul_le_mul_of_nonneg_left hv' hq)
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left hv' hk) hv' (norm_nonneg v)
      (mul_nonneg hk hr.le)
    have hs := mul_lt_mul_of_pos_right self hr
    rw [add_mul, add_mul, div_mul_cancel₀ _ hr.ne'] at hs
    linarith only [hs,hl,residual,hb]
  let K : NNReal := ⟨q + 2*(k*r), add_nonneg hq
    (mul_nonneg (by norm_num) (mul_nonneg hk hr.le))⟩
  have contract : ContractingWith K (maps.restrict f s s) := by
    refine ⟨NNReal.coe_lt_coe.mp lip, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro u v
    change dist (f u.val) (f v.val) ≤ (q + 2*(k*r)) * dist u.val v.val
    rw [dist_eq_norm, dist_eq_norm]
    unfold f
    rw [expand, expand, sub_sub_sub_comm, sub_sub_sub_cancel_right, ← map_sub]
    refine (norm_sub_le ..).trans ((add_le_add (linear _)
      (quadratic_difference B hk bilinear ((mem _).mp u.property) ((mem _).mp v.property))).trans ?_)
    exact le_of_eq (by ring)
  have hc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have h0 : (0 : E) ∈ s := Metric.mem_closedBall_self hr.le
  obtain ⟨v,hv,hfix,_⟩ := ContractingWith.exists_fixedPoint' hc maps contract h0 (edist_ne_top _ _)
  refine ⟨v,(mem _).mp hv,?_⟩
  change v - F (c + T v) = v at hfix
  exact sub_eq_self.mp hfix

/-- Use d equal to either sign of a relative admittance correction. -/
theorem impedance_bounds {g d u : ℝ} (hg : 0 ≤ g) (hd : |d| ≤ u)
    (lo : 2 ≤ g*(1-u)) (hi : g*(1+u) ≤ 2000) :
    1/2000 ≤ 1/(g*(1+d)) ∧ 1/(g*(1+d)) ≤ 1/2 := by
  have h := abs_le.mp hd
  have a := lo.trans (mul_le_mul_of_nonneg_left (show 1-u ≤ 1+d by linarith only [h.1]) hg)
  have b := (mul_le_mul_of_nonneg_left (add_le_add_left h.2 1) hg).trans hi
  exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num) a) b,
    one_div_le_one_div_of_le (by norm_num) a⟩

omit [NormedSpace ℝ E] in
/-- Combine separate voltage and admittance row estimates with a bound
on the unscaled bilinear interaction. -/
theorem collision_factor {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x : E → X) (t : E → Y) (A : X → Y → E) {k α γ : ℝ}
    (hk : 0 ≤ k) (ha : 0 ≤ α)
    (voltage : ∀ u, ‖x u‖ ≤ α * ‖u‖) (contact : ∀ v, ‖t v‖ ≤ γ * ‖v‖)
    (bound : ∀ a b, ‖A a b‖ ≤ k * ‖a‖ * ‖b‖) (u v : E) :
    ‖A (x u) (t v)‖ ≤ k*α*γ*‖u‖*‖v‖ := by
  apply (bound _ _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (voltage u) hk) (contact v)
    (norm_nonneg _) (mul_nonneg hk (mul_nonneg ha (norm_nonneg _)))).trans
  exact le_of_eq (by ring)
end Triage

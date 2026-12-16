import Stability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contact profiling, finite iterations and a posteriori error bounds

For each body x and contact channel v, iterate clip(v − q(x,z)). This
module proves existence, uniqueness, convergence and the residual bound
on any nonempty complete contact domain with the indicated retraction.
The body space may be a metric quotient, for example an unordered family
of separated inclusions with the matching distance.
-/

noncomputable section
open Filter Topology
namespace Electrode.Model

variable {X C B E : Type*} [MetricSpace X] [MetricSpace C]
    [NormedAddCommGroup B] [NormedAddCommGroup E]
    (M : Model X C B E)

/-- One projected residual step at a trial body x. -/
def step (x : X) (v : E) (z : C) : C := M.box.clip (v - M.q x z)

/-- Contact iteration from an arbitrary admissible start. -/
def run (x : X) (v : E) (z : C) (n : ℕ) : C := (M.step x v)^[n] z

def residual (x : X) (v : E) (z : C) := dist z (M.step x v z)

theorem step_exact (x : X) (z : C) : M.step x (M.Q x z) z = z := by
  unfold step Q
  rw [add_sub_cancel_right, M.box.fixes]

theorem step_change (x y : X) (u v : E) (z w : C) :
    dist (M.step x u z) (M.step y v w) ≤
      dist u v + (M.d * dist x y + M.k * dist z w) :=
  (M.box.nonexp _ _).trans ((sub_dist u (M.q x z) v (M.q y w)).trans
    (add_le_add le_rfl (M.q_bound x y z w)))

theorem contraction (x : X) (v : E) (z w : C) :
    dist (M.step x v z) (M.step x v w) ≤ M.k * dist z w := by
  simpa only [dist_self, mul_zero, zero_add] using M.step_change x x v v z w

/-- Discrepancy between two approximate contact profiles, allowing both
the candidate body and the recorded contact signal to change. -/
theorem profile_comparison (x y : X) (u v : E) (z w : C) :
    (1-M.k) * dist z w ≤ dist u v + M.residual x u z + M.residual y v w +
      M.d * dist x y := by
  have H := dist_triangle4 z (M.step x u z) (M.step y v w) w
  rw [dist_comm (M.step y v w) w] at H
  unfold residual
  linarith only [H, M.step_change x y u v z w]

/-- The observed residual decays geometrically. -/
theorem residual_run (x : X) (v : E) (z : C) (n : ℕ) :
    M.residual x v (M.run x v z n) ≤ M.k ^ n * M.residual x v z := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h : M.run x v z (n+1) = M.step x v (M.run x v z n) :=
      Function.iterate_succ_apply' _ _ _
    rw [h, pow_succ', mul_assoc]
    exact (M.contraction x v _ _).trans (mul_le_mul_of_nonneg_left ih M.hk)

/-- The two residuals control the Cauchy distance. -/
theorem run_cauchy (x : X) (v : E) (z : C) :
    CauchySeq (M.run x v z) := by
  refine cauchySeq_of_le_tendsto_0'
    (fun n => M.k ^ n * (2 * M.residual x v z / (1-M.k))) ?_ ?_
  · intro n m hnm
    have h := M.profile_comparison x x v v (M.run x v z n) (M.run x v z m)
    simp only [dist_self, mul_zero, add_zero, zero_add] at h
    have hpow : M.k ^ m ≤ M.k ^ n := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg M.hk _) (pow_le_one₀ M.hk M.hk1.le)
    dsimp only
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr M.hk1)).mpr
    have hpow' := mul_le_mul_of_nonneg_right hpow (show 0 ≤ M.residual x v z from dist_nonneg)
    linarith only [h, hpow', M.residual_run x v z n, M.residual_run x v z m]
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.hk M.hk1).mul_const
        (2 * M.residual x v z / (1-M.k))

theorem unique {x : X} {v : E} {z w : C}
    (hz : M.step x v z = z) (hw : M.step x v w = w) : z = w := by
  have h := M.contraction x v z w
  rw [hz,hw] at h
  by_contra hn
  have hh := mul_lt_mul_of_pos_right M.hk1 (dist_pos.mpr hn)
  rw [one_mul] at hh
  exact (not_lt_of_ge h) hh

/-- Banach convergence, proved here from the geometric residual bound. -/
theorem run_limit [CompleteSpace C] (x : X) (v : E) (z : C) :
    ∃ w, M.step x v w = w ∧ Tendsto (M.run x v z) atTop (𝓝 w) := by
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (M.run_cauchy x v z)
  refine ⟨w, ?_, hw⟩
  have shifted : Tendsto (fun n => M.step x v (M.run x v z n)) atTop (𝓝 w) := by
    simpa only [Function.comp_def, run, Function.iterate_succ_apply'] using
      hw.comp (tendsto_add_atTop_nat 1)
  have hstep : Tendsto (fun n => M.step x v (M.run x v z n)) atTop
      (𝓝 (M.step x v w)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := (tendsto_iff_dist_tendsto_zero.mp hw).const_mul M.k
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun n => M.contraction x v (M.run x v z n) w)
  exact tendsto_nhds_unique hstep shifted

/-- Error bound for any approximate contact profile. In particular the
observable stopping residual suffices, even when data lie outside the
range of the forward map. -/
theorem profile_fit {x y : X} {z w : C} {u : B} {v : E} {ε η r s : ℝ}
    (hp : dist (M.P x z) u ≤ ε) (hq : dist (M.Q x z) v ≤ η)
    (hfit : dist (M.P y w) u ≤ r) (hres : M.residual y v w ≤ s) :
    dist x y ≤ ((1-M.k) * (ε+r) + M.b * (η+s)) / M.margins.det ∧
    dist z w ≤ (M.d * (ε+r) + (M.gain-M.loss) * (η+s)) / M.margins.det := by
  have h1 := (M.first x y z w).trans
    (add_le_add ((dist_triangle_right _ _ _).trans (add_le_add hp hfit)) le_rfl)
  have h2 := M.profile_comparison x y (M.Q x z) v z w
  have h0 : M.residual x (M.Q x z) z = 0 := by
    rw [residual, M.step_exact, dist_self]
  rw [h0, add_zero] at h2
  exact M.margins.inverse h1
    (h2.trans (add_le_add (add_le_add hq hres) le_rfl))

section Limit
variable [CompleteSpace C] [Nonempty C]

theorem profile_exists (x : X) (v : E) : ∃ z, M.step x v z = z := by
  obtain ⟨z,h,_⟩ := M.run_limit x v (Classical.arbitrary C)
  exact ⟨z,h⟩

def profile (x : X) (v : E) : C := Classical.choose (M.profile_exists x v)

theorem fixed (x : X) (v : E) :
    M.step x v (M.profile x v) = M.profile x v :=
  Classical.choose_spec (M.profile_exists x v)

theorem profile_correct (x : X) (z : C) : M.profile x (M.Q x z) = z :=
  M.unique (M.fixed _ _) (M.step_exact x z)

theorem converge (x : X) (v : E) (z : C) :
    Tendsto (M.run x v z) atTop (𝓝 (M.profile x v)) := by
  obtain ⟨w,hw,hlim⟩ := M.run_limit x v z
  simpa only [M.unique hw (M.fixed x v)] using hlim

theorem zero_residual (x : X) (v : E) : M.residual x v (M.profile x v) = 0 := by
  rw [residual, M.fixed, dist_self]

theorem profile_error (x : X) (v : E) (z : C) (n : ℕ) :
    dist (M.run x v z n) (M.profile x v) ≤
      M.k ^ n * M.residual x v z / (1-M.k) := by
  have h := M.profile_comparison x x v v (M.run x v z n) (M.profile x v)
  simp only [dist_self, M.zero_residual, mul_zero, add_zero, zero_add] at h
  apply (le_div_iff₀ (sub_pos.mpr M.hk1)).mpr
  rw [mul_comm]
  exact h.trans (M.residual_run x v z n)

/-- For a fixed observed contact channel, the profiled body map
retains a global inverse estimate. -/
theorem profiled_inverse (x y : X) (v : E) :
    dist x y ≤ ((1-M.k) * dist (M.P x (M.profile x v)) (M.P y (M.profile y v))) /
      M.margins.det := by
  have h := M.profile_comparison x y v v (M.profile x v) (M.profile y v)
  simp only [dist_self, M.zero_residual, add_zero] at h
  have hh := M.margins.inverse (Q := 0) (M.first x y (M.profile x v) (M.profile y v)) h
  simpa only [margins, mul_zero, add_zero] using hh.1

end Limit
end Electrode.Model

#print axioms Electrode.Model.run_limit
#print axioms Electrode.Model.profile_fit
#print axioms Electrode.Model.profile_correct
#print axioms Electrode.Model.converge
#print axioms Electrode.Model.profile_error
#print axioms Electrode.Model.profiled_inverse

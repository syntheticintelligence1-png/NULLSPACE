import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detection of a high-resistance internal bottleneck

The opposing-mode estimate and body-to-terminal series bound are physical
inputs. The loaded-output lower bound needs no fixed upper bound on the
magnitude of the open transfer.
-/
namespace Industrial

theorem body_gap {A V : ℂ} {T : ℝ} (ht : 0 ≤ T)
    (energy : ‖A-V‖^2 ≤ 4*T*‖A‖) :
    ‖A‖ - ‖V‖ ≤ 2 * Real.sqrt (T*‖A‖) := by
  refine (norm_sub_norm_le A V).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ht (norm_nonneg _))]
  linarith only [energy]

theorem body_bound {a v T : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a)
    (gap : a-v ≤ 2 * Real.sqrt (T*a)) : a ≤ 2*v+4*T := by
  have amgm : 4 * Real.sqrt (T*a) ≤ a+4*T := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (add_nonneg ha (mul_nonneg (by norm_num) ht))).mp
    rw [mul_pow,Real.sq_sqrt (mul_nonneg ht ha)]
    linarith only [sq_nonneg (a-4*T)]
  linarith only [gap,amgm]

theorem self_bound {a v T z C : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a)
    (gap : a-v ≤ 2 * Real.sqrt (T*a)) (series : z ≤ a+C) :
    z ≤ 2*v+4*T+C := by
  exact series.trans (add_le_add_right (body_bound ht ha gap) C)

/-- An explicit divider identity implies the inequality used below. -/
theorem divider_lower {V Z W : ℂ} {r : ℝ} (hr : 0 < r)
    (circuit : V * ↑r = W * (↑r + Z)) :
    ‖V‖*r ≤ ‖W‖ * (r + ‖Z‖) := by
  have eq := congrArg norm circuit
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at eq
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := norm_add_le (↑r : ℂ) Z
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h

theorem bottleneck_lower {r z C T v l Y : ℝ} (hr : 0 < r) (hz : 0 ≤ z)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hl : 0 ≤ l) (hv : l ≤ v) (hy : 0 ≤ Y)
    (load : v*r ≤ Y*(r+z)) (impedance : z ≤ 2*v+4*T+C) :
    l*r/(r+2*l+4*T+C) ≤ Y := by
  have p : 0 < r+2*l+4*T+C := by linarith only [hr,hl,ht,hc]
  apply (div_le_iff₀ p).mpr
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hr hz)
  have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) hr.le)
    (show 0 ≤ r+4*T+C by linarith only [hr,ht,hc])
  have n := mul_le_mul_of_nonneg_left impedance (mul_nonneg hl hr.le)
  have u := mul_le_mul_of_nonneg_right load p.le
  have yr := mul_nonneg hy hr.le
  linarith only [m,n,u,yr]

theorem bottleneck_flag {r z C T v l Y γ F y θ : ℝ} (hr : 0 < r) (hz : 0 ≤ z)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hl : 0 ≤ l) (hv : l ≤ v) (hy : 0 ≤ Y)
    (load : v*r ≤ Y*(r+z)) (impedance : z ≤ 2*v+4*T+C)
    (hγ : 0 ≤ γ) (receiver : γ*Y-F ≤ y)
    (threshold : θ < γ*l*r/(r+2*l+4*T+C)-F) : θ < y := by
  have b := mul_le_mul_of_nonneg_left
    (bottleneck_lower hr hz hc ht hl hv hy load impedance) hγ
  rw [← mul_div_assoc, ← mul_assoc] at b
  exact threshold.trans_le ((sub_le_sub_right b F).trans receiver)

theorem complex_bottleneck_flag {A V Z W : ℂ} {r C T l γ F y θ : ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (ht : 0 ≤ T) (hl : 0 ≤ l) (hv : l ≤ ‖V‖)
    (energy : ‖A-V‖^2 ≤ 4*T*‖A‖) (series : ‖Z‖ ≤ ‖A‖+C)
    (circuit : V * ↑r = W * (↑r + Z))
    (hγ : 0 ≤ γ) (receiver : γ*‖W‖-F ≤ y)
    (threshold : θ < γ*l*r/(r+2*l+4*T+C)-F) : θ < y :=
  bottleneck_flag hr (norm_nonneg _) hc ht hl hv (norm_nonneg _) (divider_lower hr circuit)
    (self_bound ht (norm_nonneg _) (body_gap ht energy) series) hγ receiver threshold

end Industrial

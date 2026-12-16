import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating global fits of a leading observation model

X is the entire joint state space. No diameter bound on X or upper
bound on a self term is used. E is the normed additive data space.
The observation is within ε of f(x) + e(x) at the true state x.
The supplied fit oracle approximates a global minimum of the leading
residual to additive tolerance t, uniformly over all data.
-/

noncomputable section
open Filter Topology
namespace Adaptive

structure AlgebraicFit (X E : Type*) [MetricSpace X] [NormedAddCommGroup E] where
  f : X → E
  e : X → E
  fit : E → X
  c : ℝ
  L : ℝ
  B : ℝ
  t : ℝ
  hc : 0 < c
  hL : 0 ≤ L
  ht : 0 ≤ t
  gain : ∀ u v, c * dist u v ≤ dist (f u) (f v)
  change : ∀ u v, dist (e u) (e v) ≤ L * dist u v
  size : ∀ u, ‖e u‖ ≤ B
  oracle : ∀ z u, dist (f (fit z)) z ≤ dist (f u) z + t

namespace AlgebraicFit
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  (M : AlgebraicFit X E) {x : X} {y : E} {ε : ℝ}

/-- Each step uses only the same recorded data and the current estimate. -/
def run (y : E) : ℕ → X
  | 0 => M.fit y
  | n+1 => M.fit (y - M.e (run y n))

/-- No regularity or uniqueness of nearest fits is needed. -/
theorem compare (u : X) (z : E) :
    M.c * dist (M.fit z) u ≤ 2 * dist z (M.f u) + M.t := by
  have h := (M.gain (M.fit z) u).trans (dist_triangle _ z _)
  have hfit := M.oracle z u
  rw [dist_comm (M.f u) z] at hfit
  linarith only [h,hfit]

theorem initial (hnoise : dist y (M.f x + M.e x) ≤ ε) :
    M.c * dist (M.run y 0) x ≤ 2 * (M.B + ε) + M.t := by
  have h := dist_triangle y (M.f x + M.e x) (M.f x)
  have he : dist (M.f x + M.e x) (M.f x) = ‖M.e x‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  rw [he] at h
  rw [run]
  linarith only [M.compare x y, h, hnoise, M.size x]

theorem step (hnoise : dist y (M.f x + M.e x) ≤ ε) (n : ℕ) :
    M.c * dist (M.run y (n+1)) x ≤
      2 * M.L * dist (M.run y n) x + 2 * ε + M.t := by
  let u := M.run y n
  have h : dist (y - M.e u) (M.f x) ≤ ε + M.L * dist u x := by
    rw [dist_eq_norm, show y - M.e u - M.f x =
      (y - (M.f x + M.e x)) + (M.e x - M.e u) by abel]
    apply (norm_add_le _ _).trans
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (M.e x) (M.e u)]
    exact add_le_add hnoise (M.change u x)
  rw [run]
  change M.c * dist (M.fit (y - M.e u)) x ≤ 2 * M.L * dist u x + 2 * ε + M.t
  linarith only [M.compare x (y - M.e u), h]

/-- Exact finite-horizon envelope, also when the initial error is already
less than the limiting radius. -/
theorem centered (hnoise : dist y (M.f x + M.e x) ≤ ε)
    (hsmall : 2 * M.L < M.c) (n : ℕ) :
    dist (M.run y n) x - (2*ε + M.t)/(M.c - 2*M.L) ≤
      (2*M.L/M.c)^n * (dist (M.run y 0) x - (2*ε + M.t)/(M.c - 2*M.L)) := by
  let R := (2 * ε + M.t) / (M.c - 2 * M.L)
  have hR : R * (M.c - 2 * M.L) = 2 * ε + M.t :=
    div_mul_cancel₀ _ (sub_pos.mpr hsmall).ne'
  have hq := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) M.hL) M.hc.le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hq)
    rw [div_mul_eq_mul_div, le_div_iff₀ M.hc]
    change (dist (M.run y (n+1)) x - R) * M.c ≤
      2 * M.L * (dist (M.run y n) x - R)
    linarith only [M.step hnoise n, hR]

theorem bound (hnoise : dist y (M.f x + M.e x) ≤ ε)
    (hsmall : 2 * M.L < M.c) (n : ℕ) :
    dist (M.run y n) x ≤
      (2*M.L/M.c)^n * dist (M.run y 0) x + (2*ε + M.t)/(M.c - 2*M.L) := by
  have hε : 0 ≤ ε := dist_nonneg.trans hnoise
  have hR := div_nonneg (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    hε) M.ht) (sub_pos.mpr hsmall).le
  have hq := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) M.hL) M.hc.le
  exact sub_le_iff_le_add.mp ((M.centered hnoise hsmall n).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ hR) (pow_nonneg hq n)))

/-- A bound independent of the unknown initial error or the size of x. -/
theorem uniform (hnoise : dist y (M.f x + M.e x) ≤ ε)
    (hsmall : 2 * M.L < M.c) (n : ℕ) :
    dist (M.run y n) x ≤
      (2*M.L/M.c)^n * ((2*(M.B + ε) + M.t)/M.c) + (2*ε + M.t)/(M.c - 2*M.L) := by
  have hq := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) M.hL) M.hc.le
  have h0 := M.initial hnoise
  rw [mul_comm] at h0
  exact (M.bound hnoise hsmall n).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((le_div_iff₀ M.hc).mpr h0)
      (pow_nonneg hq n)) le_rfl)

/-- For any additional tolerance, one iteration count works for every
admissible state and data pair. -/
theorem eventual (ε : ℝ) (hsmall : 2 * M.L < M.c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y, dist y (M.f x + M.e x) ≤ ε →
      dist (M.run y n) x < δ + (2*ε + M.t)/(M.c - 2*M.L) := by
  have hq := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) M.hL) M.hc.le
  have hq' : 2 * M.L / M.c < 1 := (div_lt_one M.hc).mpr hsmall
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const
    ((2 * (M.B + ε) + M.t) / M.c)
  rw [zero_mul] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hδ)
  exact ⟨N, fun n hn _ _ hnoise => lt_of_le_of_lt (M.uniform hnoise hsmall n)
    (add_lt_add_right (hN n hn) _)⟩

/-- Exact leading-model fits and noiseless data imply convergence to truth. -/
theorem exact_limit (hsmall : 2 * M.L < M.c) (ht : M.t = 0) (x : X) :
    Tendsto (M.run (M.f x + M.e x)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := M.eventual 0 hsmall hδ
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  simpa only [ht, mul_zero, add_zero, zero_div] using
    hN n hn x (M.f x + M.e x) (dist_self _).le

end AlgebraicFit
end Adaptive

#print axioms Adaptive.AlgebraicFit.compare
#print axioms Adaptive.AlgebraicFit.initial
#print axioms Adaptive.AlgebraicFit.step
#print axioms Adaptive.AlgebraicFit.centered
#print axioms Adaptive.AlgebraicFit.bound
#print axioms Adaptive.AlgebraicFit.uniform
#print axioms Adaptive.AlgebraicFit.eventual
#print axioms Adaptive.AlgebraicFit.exact_limit

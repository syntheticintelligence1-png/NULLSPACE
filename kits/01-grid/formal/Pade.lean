import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- The exponential decay is bounded by a rational function. Six terms
of the positive series suffice even on the entire nonnegative ray. -/
namespace Blind

theorem pade (z : ℝ) (hz : 0 ≤ z) :
    Real.exp (-z) * (1+z/2+z^2/12) ≤ 1-z/2+z^2/12 := by
  have h := Real.sum_le_exp_of_nonneg hz 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have ha : 0 ≤ 1-z/2+z^2/12 := by nlinarith [sq_nonneg (z-3)]
  have hb : 0 ≤ z^2 - z + 2 := by nlinarith [sq_nonneg (2*z-1)]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos z)]
  linarith only [mul_le_mul_of_nonneg_right h ha,
    mul_nonneg (pow_nonneg hz 5) hb]

#print axioms pade
end Blind

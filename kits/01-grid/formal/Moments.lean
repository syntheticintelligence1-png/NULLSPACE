import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# A finite-moment certificate for separated Green modes

The decay assumption is algebraic: q is bounded by the [2/2] Padé
approximant to exp(-z), 0 < z ≤ 7/8. The proof uses finite telescoping
certificates and no extension to an infinite series.
-/
namespace Blind
open Finset
set_option maxHeartbeats 1500000

/-- A positive polynomial potential telescopes a weighted geometric sum. -/
lemma telescope (n : ℕ) {a b q : ℝ} (hq : 0 ≤ q) (hb : 0 < b)
    (hp : q * b ≤ a) (P w : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ P i) (hw : ∀ i, 0 ≤ w i)
    (hid : ∀ i, b * P i = a * (P (i+1) + w i)) :
    (∑ i ∈ range n, w i * q^(i+1)) ≤ P 0 := by
  let f (i : ℕ) := P i * q^i
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      have hi : q * (P (i+1) + w i) ≤ P i := by
        apply le_of_mul_le_mul_left _ hb
        rw [hid, show b * (q * (P (i+1) + w i)) =
            (q * b) * (P (i+1) + w i) by ring]
        exact mul_le_mul_of_nonneg_right hp (add_nonneg (hn _) (hw _))
      unfold f
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hi (pow_nonneg hq i)]
    _ ≤ P 0 := by
      rw [sum_range_sub']
      unfold f
      rw [pow_zero,mul_one]
      exact sub_le_self _ (mul_nonneg (hn _) (pow_nonneg hq n))

theorem moments (n : ℕ) {q z : ℝ} (h : 0 ≤ q) (hz : 0 < z) (hzt : z ≤ 7/8)
    (hp : q * (1 + z/2 + z^2/12) ≤ 1 - z/2 + z^2/12) :
    (∑ i ∈ range n, ((i:ℝ)+1)^1 * q^(i+1)) ≤ 1/z^2 ∧
    (∑ i ∈ range n, ((i:ℝ)+1)^2 * q^(i+1)) ≤ 2.002/z^3 ∧
    (∑ i ∈ range n, ((i:ℝ)+1)^3 * q^(i+1)) ≤ 7/z^4 ∧
    (∑ i ∈ range n, (q^(i+1))^2) ≤ 1/(2*z) := by
  let a := 1 - z/2 + z^2/12
  let b := a + z
  have ha : 0 ≤ a := by unfold a; nlinarith
  have hb : 0 < b := by unfold b; positivity
  have hp' : q*b ≤ a := by unfold b a; linarith only [hp]
  have hz1 : z ≤ 1 := by linarith
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz.le hz1
  have hz4 : z^4 ≤ 1 := pow_le_one₀ hz.le hz1
  have hz6 : z^6 ≤ 1 := pow_le_one₀ hz.le hz1
  have hz8 : z^8 ≤ 1 := pow_le_one₀ hz.le hz1
  refine ⟨?_, ?_, ?_, ?_⟩
  · let P := fun (i : ℕ) => i*z*a + a*b
    have t := telescope n h hb hp' P (fun i => ((i:ℝ)+1)^1 * z^2)
      (by intro i; unfold P; positivity) (by intro i; positivity)
      (by intro i; unfold P b; push_cast; ring)
    rw [le_div_iff₀ (by positivity), sum_mul]
    calc
      _ = ∑ i ∈ range n, (((i:ℝ)+1)^1 * z^2) * q^(i+1) :=
        sum_congr rfl (fun _ _ => by ring)
      _ ≤ P 0 := t
      _ ≤ 1 := by
        unfold P b a
        push_cast
        linarith only [mul_le_mul_of_nonneg_left hz2 (sq_nonneg z), sq_nonneg z]
  · let P := fun (i : ℕ) => (i:ℝ)^2*z^2*a + 2*i*z*a*b + a*b*(a+b)
    have t := telescope n h hb hp' P (fun i => ((i:ℝ)+1)^2 * z^3)
      (by intro i; unfold P; positivity) (by intro i; positivity)
      (by intro i; unfold P b; push_cast; ring)
    rw [le_div_iff₀ (by positivity), sum_mul]
    calc
      _ = ∑ i ∈ range n, (((i:ℝ)+1)^2 * z^3) * q^(i+1) :=
        sum_congr rfl (fun _ _ => by ring)
      _ ≤ P 0 := t
      _ ≤ 2.002 := by
        unfold P b a
        push_cast
        linarith only [hz6]
  · let P := fun (i : ℕ) => (i:ℝ)^3*z^3*a + 3*(i:ℝ)^2*z^2*a*b
        + 3*i*z*a*b*(a+b) + a*b*(a^2 + 4*a*b + b^2)
    have t := telescope n h hb hp' P (fun i => ((i:ℝ)+1)^3 * z^4)
      (by intro i; unfold P; positivity) (by intro i; positivity)
      (by intro i; unfold P b; push_cast; ring)
    rw [le_div_iff₀ (by positivity), sum_mul]
    calc
      _ = ∑ i ∈ range n, (((i:ℝ)+1)^3 * z^4) * q^(i+1) :=
        sum_congr rfl (fun _ _ => by ring)
      _ ≤ P 0 := t
      _ ≤ 7 := by
        unfold P b a
        push_cast
        linarith only [hz4,hz8]
  · have ha1 : a ≤ 1 := by unfold a; nlinarith
    have hq : q ≤ 1 := by
      apply le_of_mul_le_mul_right _ hb
      unfold b at *
      linarith only [hp',hz]
    have hu : q*(1+z) ≤ 1 := by
      unfold b at hp'
      nlinarith only [hp', mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ha1)]
    have hv : q^2 * (1+2*z) ≤ 1 := by
      have t := pow_le_one₀ (show 0 ≤ q*(1+z) by positivity) hu (n:=2)
      linarith only [t, sq_nonneg (q*z)]
    have t := telescope n (sq_nonneg q) (show 0 < 1 + 2*z by positivity)
      hv (fun _ => 1) (fun _ => 2*z) (by intro; norm_num)
      (by intro; positivity) (by intro; ring)
    rw [le_div_iff₀ (by positivity), sum_mul]
    refine le_trans (le_of_eq ?_) t
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (i+1) 2, mul_comm]
#print axioms moments
end Blind

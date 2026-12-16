import Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
namespace Blind
open Real Finset
set_option maxHeartbeats 1700000
def theta (m p : ℕ) := Real.pi * ((p:ℝ)+1) / ((m:ℝ)+1)
def dc (m p y : ℕ) := Real.cos (theta m p * ((y:ℝ)+1/2))
def tmode (m p : ℕ) := 2 * Real.sin (theta m p / 2)

theorem dct_eigen (m : ℕ) : ∀ i ∈ range m, ∀ y ≤ m,
    2*dc m i y - dc m i (y-1) - dc m i (min (y+1) m) = (tmode m i)^2 * dc m i y := by
  intro i _ y hy
  set t := theta m i
  let z := t*((y:ℝ)+1/2)
  have hm : t*((m:ℝ)+1) = ((i+1:ℕ):ℝ)*π := by
    unfold t theta; push_cast; field_simp;ring
  have lo : dc m i (y-1) = cos (z-t) := by
    cases y with
    | zero =>
      unfold dc z
      rw [show t*((↑(0:ℕ):ℝ)+1/2)-t = -(t*(0+1/2)) by push_cast; ring,cos_neg]
      simp [t]
    | succ y => unfold dc z; congr 1; simp [t]; ring
  have hi : dc m i (min (y+1) m) = cos (z+t) := by
    rcases hy.eq_or_lt with h|h
    · subst y
      rw [min_eq_right (by omega)]
      change cos z = _
      have h0 : sin (t*((m:ℝ)+1)) = 0 := by rw [hm,sin_nat_mul_pi]
      rw [show z+t=t*((m:ℝ)+1)+t/2 by unfold z; ring,
        show z=t*((m:ℝ)+1)-t/2 by unfold z; ring,cos_sub,cos_add,h0]; ring
    · rw [min_eq_left (by omega)]
      unfold dc z; congr 1; push_cast; unfold t; ring
  have hc : cos t = 1-2*(sin (t/2))^2 := by
    have h := cos_two_mul' (t/2)
    rw [show 2*(t/2)=t by ring] at h
    linarith [sin_sq_add_cos_sq (t/2)]
  rw [lo,hi]
  change 2*cos z - cos (z-t) - cos (z+t) = (2*sin (t/2))^2*cos z
  rw [cos_add,cos_sub,hc];ring

lemma cosSum (m : ℕ) (x : ℝ) (h : sin (((m:ℝ)+1)*x) = 0)
    (h1 : -2*π < x) (h2 : x < 2*π) :
    2 * (∑ i ∈ range m, cos (((i:ℝ)+1)*x)) =
      (if x = 0 then 2*((m:ℝ)+1) else 0) - 1 - cos (((m:ℝ)+1)*x) := by
  by_cases hz : x = 0
  · simp [hz];ring
  rw [if_neg hz]
  have hn : sin (x/2) ≠ 0 := by
    rcases lt_or_gt_of_ne hz with hneg|hpos
    · have hp := sin_pos_of_pos_of_lt_pi (x := -(x/2)) (by linarith) (by linarith)
      rw [sin_neg] at hp
      linarith
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  apply mul_left_cancel₀ hn
  let f (j : ℕ) := sin (((j:ℝ)+1/2)*x)
  calc
    _ = ∑ i ∈ range m, (f (i+1) - f i) := by
      rw [← mul_assoc,mul_sum]
      apply sum_congr rfl
      intro i _
      unfold f; push_cast
      rw [show ((i:ℝ)+1+1/2)*x = ((i:ℝ)+1)*x+x/2 by ring,
          show ((i:ℝ)+1/2)*x = ((i:ℝ)+1)*x-x/2 by ring,sin_add,sin_sub]
      ring
    _ = _ := by
      rw [sum_range_sub]
      unfold f
      rw [show ((m:ℝ)+1/2)*x = ((m:ℝ)+1)*x-x/2 by ring,sin_sub,h,
          show ((↑(0:ℕ):ℝ)+1/2)*x = x/2 by push_cast; ring];ring

theorem dct_complete (m : ℕ) : ∀ j ≤ m, ∀ y ≤ m,
    (2/((m:ℝ)+1)) * (∑ i ∈ range m, dc m i y * dc m i j) =
    (if y = j then 1 else 0) - 1/((m:ℝ)+1) := by
  intro j hj y hy
  let n := (m:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  let a := ((y:ℝ) - j)*π/n
  let b := ((y:ℝ) + j + 1)*π/n
  have ha : n*a = (y:ℝ)*π - (j:ℝ)*π := by unfold a; field_simp; ring
  have hb : n*b = ((y:ℝ)*π + (j:ℝ)*π)+π := by unfold b; field_simp; ring
  have sa : sin (n*a) = 0 := by rw [ha,sin_sub,sin_nat_mul_pi,sin_nat_mul_pi];ring
  have sb : sin (n*b) = 0 := by rw [hb,sin_add_pi,sin_add,sin_nat_mul_pi,sin_nat_mul_pi];ring
  have ca : cos (n*b) = -cos (n*a) := by
    rw [ha,hb,cos_add_pi,cos_add,cos_sub,sin_nat_mul_pi];ring
  have hx : (y:ℝ) ≤ m := by exact_mod_cast hy
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  have ha' : -2*π < a ∧ a < 2*π := by
    unfold a
    rw [lt_div_iff₀ hn,div_lt_iff₀ hn]
    unfold n
    constructor <;> nlinarith [pi_pos, Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) y]
  have hb' : 0 < b ∧ b < 2*π := by
    unfold b
    constructor
    · positivity
    rw [div_lt_iff₀ hn];unfold n
    nlinarith [pi_pos]
  have s1 := cosSum m a sa ha'.1 ha'.2
  have s2 := cosSum m b sb (by linarith [hb'.1,pi_pos]) hb'.2
  have e : a = 0 ↔ y = j := by simp [a,hn.ne',pi_pos.ne',sub_eq_zero]
  rw [if_neg hb'.1.ne',ca] at s2
  rw [if_congr e rfl rfl] at s1
  have h : 2 * (∑ i ∈ range m, dc m i y * dc m i j) =
      (∑ i ∈ range m, cos (((i:ℝ)+1)*a)) + (∑ i ∈ range m, cos (((i:ℝ)+1)*b)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    let u := theta m i*((y:ℝ)+1/2)
    let v := theta m i*((j:ℝ)+1/2)
    change 2*(cos u*cos v) = _
    rw [show ((i:ℝ)+1)*a = u-v by unfold a u v theta n; ring,
        show ((i:ℝ)+1)*b = u+v by unfold b u v theta n; ring,
        cos_sub,cos_add];ring
  rw [div_mul_eq_mul_div,h]
  by_cases eq : y = j
  · rw [if_pos eq] at s1 ⊢; field_simp; linarith
  · rw [if_neg eq] at s1 ⊢; field_simp; linarith

theorem tmode_bound (m i : ℕ) (hi : i ∈ range m) :
    0 ≤ tmode m i ∧ tmode m i ≤ 2 ∧
    tmode m i ≤ (22/7/((m:ℝ)+1))*((i:ℝ)+1) := by
  rw [mem_range] at hi
  have hθ : 0 ≤ theta m i := by unfold theta; positivity
  have hπ : theta m i < π := by
    rw [theta,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ hi) pi_pos
  unfold tmode
  refine ⟨mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)), by linarith [sin_le_one (theta m i/2)], ?_⟩
  calc
    _ ≤ theta m i := by linarith [sin_le (show 0 ≤ theta m i/2 by linarith)]
    _ = (π/((m:ℝ)+1))*((i:ℝ)+1) := by unfold theta; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith [pi_lt_d4]) (by positivity)) (by positivity)

#print axioms dct_eigen
#print axioms dct_complete
#print axioms tmode_bound
end Blind

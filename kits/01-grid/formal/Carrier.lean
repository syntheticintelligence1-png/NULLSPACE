import Grid
import Mathlib.Data.Real.Sqrt

/-!
# Alternating harmonic carriers on the finite square

Vertices have coordinates 0,...,m and n=m+1. Edge differences use
the forward convention in Grid. The path Laplacian copies the endpoint
into its missing neighbor, giving the ordinary unweighted finite grid.
We separate the side contributions from the top/bottom corrections,
so corners are included by addition.
-/
noncomputable section
namespace Grid.Carrier
open Grid
set_option maxHeartbeats 1400000

def q : ℝ := 3 - Real.sqrt 8

theorem root : 0 < q ∧ q < 1 ∧ q^2 - 6*q + 1 = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)
  have h' := Real.sqrt_nonneg (8:ℝ)
  unfold q
  refine ⟨?_,?_,?_⟩ <;> nlinarith

lemma hq : 1 - q ≠ 0 := by linarith [root.2.1]

def wave (y : ℕ) := (-1:ℝ)^y
def ramp (y : ℕ) := (y:ℝ) * wave y
def left (w : ℕ → ℝ) : Field := fun x y => q^(x+1)*w y/(1-q)
def right (m : ℕ) (w : ℕ → ℝ) : Field := fun x y => left w (m-x) y

abbrev fL := left wave
abbrev fR (m : ℕ) := right m wave
abbrev yfL := left ramp
abbrev yfR (m : ℕ) := right m ramp

theorem carriers (m x y : ℕ) (hx : x ≤ m) :
    fL x y = q^(x+1)*(-1:ℝ)^y/(1-q) ∧
    fR m x y = q^(m+1-x)*(-1:ℝ)^y/(1-q) ∧
    yfL x y = (y:ℝ)*fL x y ∧ yfR m x y = (y:ℝ)*fR m x y := by
  unfold fL fR yfL yfR right left ramp wave
  rw [show m+1-x = m-x+1 by omega]
  exact ⟨rfl,rfl,by ring,by ring⟩

def Alternating (w : ℕ → ℝ) : Prop := ∀ y : ℕ, 0 < y →
  w (y-1) + w (y+1) = -2*w y

lemma wave_alt : Alternating wave := by
  intro y hy
  unfold wave
  have h : (-1:ℝ)^y = (-1:ℝ)^(y-1)*(-1) := by
    rw [←pow_succ, Nat.sub_add_cancel hy]
  rw [pow_succ, h]
  ring

lemma ramp_alt : Alternating ramp := by
  intro y hy
  unfold ramp wave
  have h : (-1:ℝ)^y = (-1:ℝ)^(y-1)*(-1) := by
    rw [←pow_succ, Nat.sub_add_cancel hy]
  rw [pow_succ, h,Nat.cast_sub hy]
  push_cast
  ring

/-- Rightward edge increments, for either profile. -/
theorem increments (w : ℕ → ℝ) (m r y : ℕ) (hr : 1 ≤ r) (hr' : r ≤ m) :
    drop (.H (r-1) y) (left w) = -(q^r)*w y ∧
    drop (.H (r-1) y) (right m w) = q^(m+1-r)*w y := by
  have hn := hq
  simp only [drop,right,left]
  rw [Nat.sub_add_cancel hr,show m-(r-1) = m-r+1 by omega,
      show m+1-r = m-r+1 by omega, pow_succ q r, pow_succ q (m-r+1)]
  constructor <;> field_simp <;> ring

theorem horizontal (m r y : ℕ) (hr : 1 ≤ r) (hr' : r ≤ m) :
    drop (.H (r-1) y) fL = -(q^r)*wave y ∧
    drop (.H (r-1) y) (fR m) = q^(m+1-r)*wave y ∧
    drop (.H (r-1) y) yfL = -(q^r)*ramp y ∧
    drop (.H (r-1) y) (yfR m) = q^(m+1-r)*ramp y :=
  ⟨(increments wave m r y hr hr').1, (increments wave m r y hr hr').2,
    increments ramp m r y hr hr'⟩

/-- Exact positive Laplacian with duplicate endpoints. -/
def lap (m : ℕ) (u : Field) (x y : ℕ) :=
  4*u x y - u (x-1) y - u (min (x+1) m) y -
    u x (y-1) - u x (min (y+1) m)

/-- Use the alternating recurrence to extend in y across both ends.
The reflected x boundaries are still present. -/
def side (m : ℕ) (u : Field) (x y : ℕ) :=
  6*u x y - u (x-1) y - u (min (x+1) m) y

def weights (m x : ℕ) (a : ℝ) :=
  (if x = 0 then a else 0) - (if x = m then q^(m+1)*a else 0)

theorem side_left (w : ℕ → ℝ) (m x y : ℕ) (hm : 0 < m) (hx : x ≤ m) :
    side m (left w) x y = weights m x (w y) := by
  have hn := hq
  unfold side weights left
  by_cases hl : x = 0
  · subst x
    simp only [Nat.zero_sub,zero_add,min_eq_left (show 1 ≤ m from hm),if_true,if_neg hm.ne]
    field_simp
    linear_combination -w y * root.2.2
  have hL : x-1+1 = x := by omega
  rw [if_neg hl,hL,pow_succ q x]
  by_cases hh : x = m
  · subst x
    rw [if_pos rfl,min_eq_right (by omega),pow_succ]
    field_simp
    linear_combination -(w y * q^m) * root.2.2
  · rw [if_neg hh,min_eq_left (by omega),pow_succ q (x+1),pow_succ q x]
    field_simp
    linear_combination -(w y * q^x) * root.2.2

theorem side_right (w : ℕ → ℝ) (m x y : ℕ) (hm : 0 < m) (hx : x ≤ m) :
    side m (right m w) x y = weights m (m-x) (w y) := by
  rw [←side_left w m (m-x) y hm (by omega)]
  unfold side right
  rw [show m-(x-1) = min (m-x+1) m by omega,
      show m - min (x+1) m = m-x-1 by omega]
  ring

/-- Actual top and bottom contributions, including the four corners. -/
def endLoad (m : ℕ) (u : Field) (x y : ℕ) :=
  (if y = 0 then -3*u x 0 - u x 1 else 0) +
  (if y = m then -3*u x m - u x (m-1) else 0)

lemma load_rule (m x y : ℕ) (hm : 0 < m) (hy : y ≤ m) (u : Field)
    (ha : 0 < y → y < m → u x (y-1) + u x (y+1) = -2*u x y) :
    lap m u x y = side m u x y + endLoad m u x y := by
  unfold lap side endLoad
  by_cases h : y = 0
  · subst y
    simp only [Nat.zero_sub,zero_add,min_eq_left (show 1 ≤ m from hm),if_true,if_neg hm.ne]
    ring
  by_cases h' : y=m
  · subst y
    rw [if_neg h,if_pos rfl,min_eq_right (show m ≤ m+1 by omega)]
    ring
  rw [if_neg h,if_neg h',min_eq_left (show y+1 ≤ m by omega)]
  linarith only [ha (by omega) (by omega)]

theorem loads {w : ℕ → ℝ} (ha : Alternating w) {m x y : ℕ}
    (hm : 0 < m) (hx : x ≤ m) (hy : y ≤ m) :
    lap m (left w) x y = weights m x (w y) + endLoad m (left w) x y ∧
    lap m (right m w) x y = weights m (m-x) (w y) + endLoad m (right m w) x y := by
  have h (z : ℕ) (h₀ : 0 < y) (_ : y < m) :
      left w z (y-1) + left w z (y+1) = -2*left w z y := by
    unfold left
    rw [← add_div, ← mul_add,ha y h₀]
    ring
  rw [load_rule m x y hm hy (left w) (h x),side_left w m x y hm hx,
      load_rule m x y hm hy (right m w) (h (m-x)),side_right w m x y hm hx]
  exact ⟨rfl,rfl⟩

theorem noncorner {w : ℕ → ℝ} (ha : Alternating w) {m x y : ℕ}
    (hx : x ≤ m) (hy : 0 < y) (hy' : y < m) :
    lap m (left w) x y = weights m x (w y) ∧
    lap m (right m w) x y = weights m (m-x) (w y) := by
  simpa only [endLoad,if_neg hy.ne',if_neg hy'.ne,zero_add,add_zero] using
    loads ha (by omega) hx hy'.le

theorem harmonic {m x y : ℕ} (hx : 0 < x) (hx' : x < m) (hy : 0 < y) (hy' : y < m) :
    lap m fL x y = 0 ∧ lap m (fR m) x y = 0 ∧
    lap m yfL x y = 0 ∧ lap m (yfR m) x y = 0 := by
  have h (w : ℕ → ℝ) (hw : Alternating w) :
      lap m (left w) x y = 0 ∧ lap m (right m w) x y = 0 := by
    have hw₀ : weights m x (w y) = 0 := by unfold weights; split_ifs <;> first | omega | ring
    have hw₁ : weights m (m-x) (w y) = 0 := by unfold weights; split_ifs <;> first | omega | ring
    rw [(noncorner hw hx'.le hy hy').1, (noncorner hw hx'.le hy hy').2,hw₀,hw₁]
    exact ⟨rfl,rfl⟩
  exact ⟨(h wave wave_alt).1,(h wave wave_alt).2,h ramp ramp_alt⟩

theorem sides {w : ℕ → ℝ} (ha : Alternating w) {m y : ℕ}
    (hy : 0 < y) (hy' : y < m) :
    lap m (left w) 0 y = w y ∧ lap m (left w) m y = -(q^(m+1))*w y ∧
    lap m (right m w) 0 y = -(q^(m+1))*w y ∧ lap m (right m w) m y = w y := by
  have hm : 0 < m := by omega
  obtain ⟨a,b⟩ := noncorner ha (Nat.zero_le m) hy hy'
  obtain ⟨c,d⟩ := noncorner ha (le_refl m) hy hy'
  simp [a,b,c,d,weights,hm.ne,hm.ne']

#print axioms root
#print axioms horizontal
#print axioms loads
#print axioms harmonic
#print axioms sides
end Grid.Carrier

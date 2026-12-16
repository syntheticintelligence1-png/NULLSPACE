import Green
import Bridge

/-!
# From a path eigenbasis to actual vertical voltage differences

The input needed from the transverse basis is only the reflecting
eigenvector identity and completeness excluding the constant mode.
The constant mode disappears for a vertical dipole. Reciprocity then
transfers the result to the measured drop for an arbitrary load.
-/
namespace Blind
open Finset Grid
noncomputable section
set_option maxHeartbeats 1800000

variable {m x y : ℕ}

def plap (m : ℕ) (u : ℕ → ℝ) (i : ℕ) :=
  2 * u i - u (i-1) - u (min (i+1) m)

lemma line_parts (m : ℕ) (u v : ℕ → ℝ) :
    line m u v = ∑ i ∈ range (m+1), plap m u i * v i := by
  have h (i : ℕ) : plap m u i * v i =
      (u i - u (i-1))*v i + (u i - u (min (i+1) m))*v i := by unfold plap; ring
  simp only [h,sum_add_distrib]
  rw [sum_range_succ' (f:=fun i => (u i-u (i-1))*v i),
      sum_range_succ (f:=fun i => (u i-u (min (i+1) m))*v i)]
  simp only [Nat.zero_sub, Nat.add_sub_cancel, min_eq_right (Nat.le_succ _),
      sub_self,zero_mul,add_zero]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [min_eq_left (show i+1 ≤ m from mem_range.mp hi)]
  ring

def glap (m : ℕ) (u : Field) (i j : ℕ) :=
  plap m (fun k => u k j) i + plap m (u i) j

theorem node_energy (m : ℕ) (u v : Field) :
    E m u v = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), glap m u i j * v i j := by
  simp only [E, line_parts, glap, add_mul, sum_add_distrib]
  rw [sum_comm (f:=fun j i => plap m (fun k => u k j) i * v i j)]

lemma glap_sum (m i j : ℕ) (c : ℝ) (u : ℕ → Field) :
    glap m (fun a b => c * ∑ p ∈ range m, u p a b) i j =
    c * ∑ p ∈ range m, glap m (u p) i j := by
  simp only [glap,plap,sum_add_distrib,sum_sub_distrib,←mul_sum]
  ring

lemma green_symm (r : ℝ) (n i j : ℕ) : green r n i j = green r n j i := by
  unfold green kernel
  rw [add_comm (i-j) (j-i), add_comm i j]

lemma mode_equation (hm : 0 < m) (hx : x ≤ m)
    {r t : ℝ} (hr : 0 < r) (hu : r < 1) (htr : r*t^2=(1-r)^2)
    (c : ℕ → ℝ) (eigen : ∀ y ≤ m, 2*c y - c (y-1) - c (min (y+1) m) = t^2 * c y)
    (a : ℝ) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    glap m (fun k l => a * (c l * green r (m+1) x k)) i j =
      (if i=x then 1 else 0) * (a * c j) := by
  have h := path_resolvent (n:=m+1) (i:=i) (j:=x) (by omega) (by omega)
    (by omega) hr hu htr
  rw [Nat.add_sub_cancel, green_symm r _ i x, green_symm r _ (i-1) x,
      green_symm r _ (min (i+1) m) x] at h
  unfold glap plap
  linear_combination a * c j * h + a * green r (m+1) x i * eigen j hj

def vertical (m x y : ℕ) (C : ℕ → ℕ → ℝ) (r : ℕ → ℝ) : Field :=
  fun i j => (2/((m:ℝ)+1)) * ∑ p ∈ range m,
    (C p (y+1) - C p y) * (C p j * green (r p) (m+1) x i)

theorem vertical_node (hm : 0 < m) (hx : x ≤ m) (hy : y < m)
    (C : ℕ → ℕ → ℝ) (t r : ℕ → ℝ)
    (hr : ∀ p ∈ range m, 0 < r p) (hu : ∀ p ∈ range m, r p < 1)
    (htr : ∀ p ∈ range m, r p*(t p)^2 = (1-r p)^2)
    (eigen : ∀ p ∈ range m, ∀ y ≤ m,
      2*C p y - C p (y-1) - C p (min (y+1) m) = (t p)^2 * C p y)
    (complete : ∀ j ≤ m, ∀ y ≤ m, (2/((m:ℝ)+1)) * (∑ p ∈ range m, C p y * C p j)
      = (if y = j then 1 else 0) - 1/((m:ℝ)+1))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    glap m (vertical m x y C r) i j =
      (if i=x then 1 else 0) * ((if j=y+1 then 1 else 0) - (if j=y then 1 else 0)) := by
  unfold vertical
  rw [glap_sum m i j _ (fun p k l => (C p (y+1)-C p y) * (C p l * green (r p) (m+1) x k))]
  calc
    _ = (2/((m:ℝ)+1)) * ∑ p ∈ range m,
          (if i=x then 1 else 0) * ((C p (y+1)-C p y) * C p j) := by
      congr 1
      exact sum_congr rfl fun p hp => mode_equation hm hx (hr p hp) (hu p hp)
        (htr p hp) (C p) (eigen p hp) _ hi hj
    _ = _ := by
      simp only [←mul_sum, sub_mul, sum_sub_distrib]
      rw [mul_left_comm, mul_sub]
      have h₁ := complete j hj (y+1) (by omega)
      have h₂ := complete j hj y (by omega)
      rw [h₁,h₂]
      simp only [show y+1 = j ↔ j = y+1 from eq_comm, show y = j ↔ j = y from eq_comm]
      ring

theorem vertical_energy (hm : 0 < m) (hx : x ≤ m) (hy : y < m)
    (C : ℕ → ℕ → ℝ) (t r : ℕ → ℝ)
    (hr : ∀ p ∈ range m, 0 < r p) (hu : ∀ p ∈ range m, r p < 1)
    (htr : ∀ p ∈ range m, r p*(t p)^2 = (1-r p)^2)
    (eigen : ∀ p ∈ range m, ∀ y ≤ m,
      2*C p y - C p (y-1) - C p (min (y+1) m) = (t p)^2 * C p y)
    (complete : ∀ j ≤ m, ∀ y ≤ m, (2/((m:ℝ)+1)) * (∑ p ∈ range m, C p y * C p j)
      = (if y = j then 1 else 0) - 1/((m:ℝ)+1))
    (v : Field) : E m (vertical m x y C r) v = drop (.Vt x y) v := by
  rw [node_energy]
  calc
    _ = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
         (if i=x then 1 else 0) * ((if j=y+1 then 1 else 0) - (if j=y then 1 else 0))
         * v i j := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [vertical_node hm hx hy C t r hr hu htr eigen complete
        (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := by
      have h₁ : x ∈ range (m+1) := mem_range.mpr (by omega)
      have h₂ : y ∈ range (m+1) := mem_range.mpr (by omega)
      have h₃ : y+1 ∈ range (m+1) := mem_range.mpr (by omega)
      simp only [mul_assoc, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
                 ←Finset.ite_sum_zero, drop]
      simp [h₁,h₂,h₃, show x < m+1 by omega, show y+1 < m+1 by omega, show y < m+1 by omega]

theorem voltage_expansion (hm : 0 < m) (hx : x ≤ m) (hy : y < m)
    (C : ℕ → ℕ → ℝ) (t r : ℕ → ℝ)
    (hr : ∀ p ∈ range m, 0 < r p) (hu : ∀ p ∈ range m, r p < 1)
    (htr : ∀ p ∈ range m, r p*(t p)^2 = (1-r p)^2)
    (eigen : ∀ p ∈ range m, ∀ y ≤ m,
      2*C p y - C p (y-1) - C p (min (y+1) m) = (t p)^2 * C p y)
    (complete : ∀ j ≤ m, ∀ y ≤ m, (2/((m:ℝ)+1)) * (∑ p ∈ range m, C p y * C p j)
      = (if y = j then 1 else 0) - 1/((m:ℝ)+1))
    (b : Grid.Node m → ℝ) (u : Grid.Field)
    (hb : ∀ v, Grid.E m u v = ∑ s, b s * Grid.sample m v s) :
    Grid.drop (.Vt x y) u = (2/((m:ℝ)+1)) * ∑ i ∈ range m,
      (C i (y+1) - C i y) * (∑ s, b s * (C i s.2.val * green (r i) (m+1) x s.1.val)) := by
  rw [←vertical_energy hm hx hy C t r hr hu htr eigen complete, symmE, hb]
  simp only [sample,vertical,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro s _
  ring

#print axioms voltage_expansion
end
end Blind

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/- Boundary tomography on the (m+1) by (m+1) unit square grid.
   The functions on ℕ × ℕ are only sampled on [0,m]².
   No asymptotic or continuum assumptions. -/
namespace Grid
open Finset
set_option maxHeartbeats 1000000
abbrev Field := ℕ → ℕ → ℝ
def U : Field := fun x y => x + (y : ℝ)
def V : Field := fun x y => (x:ℝ)^2 - (y:ℝ)^2
def W : Field := fun x y => (x:ℝ) * y

inductive Edge
  | H (i j : ℕ)
  | Vt (i j : ℕ)
  deriving DecidableEq
open Edge

def Good (m : ℕ) : Edge → Prop
  | H i j => i < m ∧ j ≤ m
  | Vt i j => i ≤ m ∧ j < m

def drop (e : Edge) (p : Field) : ℝ :=
  match e with
  | H i j => p (i+1) j - p i j
  | Vt i j => p i (j+1) - p i j

def A : Edge → ℤ
  | H i _ => 2*(i:ℤ)+1
  | Vt _ j => -(2*(j:ℤ)+1)
def B : Edge → ℤ
  | H _ j => j
  | Vt i _ => i

@[simp] theorem dU (e : Edge) : drop e U = 1 := by
  cases e <;> simp [drop,U]
@[simp] theorem dV (e : Edge) : drop e V = A e := by
  cases e <;> simp [drop,V,A] <;> ring
@[simp] theorem dW (e : Edge) : drop e W = B e := by
  cases e <;> simp [drop,W,B] <;> ring

theorem address (e f : Edge) (a : A e = A f) (b : B e = B f) : e = f := by
  cases e <;> cases f <;> simp [A,B] at * <;> omega

def line (m : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, (u (i+1) - u i) * (v (i+1) - v i)
def E (m : ℕ) (u v : Field) : ℝ :=
  (∑ j ∈ range (m+1), line m (fun i => u i j) (fun i => v i j)) +
  (∑ i ∈ range (m+1), line m (u i) (v i))

theorem symmE (m : ℕ) (u v : Field) : E m u v = E m v u := by
  have h : ∀ x y, line m x y = line m y x := by
    intro x y
    unfold line
    exact sum_congr rfl fun i _ => mul_comm _ _
  unfold E
  congr 1 <;> exact sum_congr rfl fun i _ => h _ _

theorem parts (m : ℕ) (u v : ℕ → ℝ) (c d : ℝ)
    (h : ∀ i, u (i+1) - u i = c*(2*(i:ℝ)+1)+d) :
    line m u v = ((c*(2*(m:ℝ)+1)+d)*v m + (c-d)*v 0)
      - 2*c*(∑ i ∈ range (m+1), v i) := by
  induction m with
  | zero => simp [line]; ring
  | succ m ih =>
    unfold line at *
    rw [sum_range_succ, ih, h, sum_range_succ v (m+1)]
    push_cast
    ring

theorem drive (m : ℕ) (v : Field) :
    E m U v = ∑ i ∈ range (m+1), (v m i - v 0 i + (v i m - v i 0)) := by
  have h (u w : ℕ → ℝ) (hu : ∀ i, u (i+1) - u i = 1) :
      line m u w = w m - w 0 := by
    simp only [line,hu,one_mul,sum_range_sub]
  rw [E,sum_add_distrib]
  congr 1 <;> refine sum_congr rfl fun i _ => h _ _ ?_ <;> intro j <;> simp [U]

theorem pickupW (m : ℕ) (v : Field) :
    E m W v = ∑ i ∈ range (m+1), (i:ℝ)*(v m i - v 0 i + (v i m - v i 0)) := by
  have h (u w : ℕ → ℝ) (a : ℝ) (hu : ∀ i, u (i+1) - u i = a) :
      line m u w = a * (w m - w 0) := by
    simp only [line,hu,← mul_sum,sum_range_sub]
  simp only [E,mul_add,sum_add_distrib]
  congr 1 <;> refine sum_congr rfl fun i _ => h _ _ _ ?_ <;> intro j <;> simp [W] <;> ring

theorem pickupV (m : ℕ) (v : Field) :
    E m V v = ∑ i ∈ range (m+1),
      ((2*(m:ℝ)+1)*v m i + v 0 i + (-(2*(m:ℝ)+1)*v i m - v i 0)) := by
  have h1 (j : ℕ) : line m (fun i => V i j) (fun i => v i j) =
      ((2*(m:ℝ)+1)*v m j + v 0 j) - 2*(∑ i ∈ range (m+1), v i j) := by
    have h := parts m (fun i => V i j) (fun i => v i j) 1 0 (by intro i; simp [V]; ring)
    simpa using h
  have h2 (i : ℕ) : line m (V i) (v i) =
      (-(2*(m:ℝ)+1)*v i m - v i 0) - (-2)*(∑ j ∈ range (m+1), v i j) := by
    rw [parts m (V i) (v i) (-1) 0 (by intro j; simp [V]; ring)]
    ring
  simp only [E,h1,h2,sum_sub_distrib,sum_add_distrib,← mul_sum,← Finset.sum_neg_distrib]
  rw [sum_comm (f := fun j i => v i j)]
  ring
end Grid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# A strict path Green ordering for the three-pair anisotropy theorem

Here m = n - 2, so the edge indices in the paper are one larger than
the Fin indices below. We prove the strict ratio comparison for every
positive power of the actual one-dimensional kernel, using a two-index
summation identity. No assertions about the two-dimensional Laurent
series are assumed or proved by this file.
-/

namespace PathOrder
noncomputable section
open Finset
set_option maxHeartbeats 1500000
variable {m : ℕ}
abbrev Site (m : ℕ) := Fin (m + 1)
def L (i : Site m) : ℝ := i.val + (1:ℝ)
def R (i : Site m) : ℝ := m + (1:ℝ) - i.val
def G (i j : Site m) : ℝ :=
  min (L i) (L j) * min (R i) (R j) / ((m:ℝ)+2)

lemma lp (i : Site m) : 0 < L i := by unfold L; positivity
lemma rp (i : Site m) : 0 < R i := by
  have hi : (i.val:ℝ) < (m:ℝ)+1 := by exact_mod_cast i.isLt
  exact sub_pos.mpr hi
lemma Llt {i j : Site m} (h : i < j) : L i < L j := by
  unfold L
  have ht : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast Fin.lt_def.mp h
  linarith
lemma Rlt {i j : Site m} (h : i < j) : R j < R i := by
  exact sub_lt_sub_left (by exact_mod_cast Fin.lt_def.mp h) _
lemma Gpos (i j : Site m) : 0 < G i j :=
  div_pos (mul_pos (lt_min (lp i) (lp j)) (lt_min (rp i) (rp j))) (by positivity)

lemma min_order {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) :
    min a d * min b c ≤ min a c * min b d := by
  rcases le_total c a with h|h
  · rw [min_eq_right h, min_eq_right (h.trans hab), mul_comm (min a d)]
    exact mul_le_mul_of_nonneg_left (min_le_min hab le_rfl) hc
  · rw [min_eq_left h, min_eq_left (h.trans hcd)]
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hcd) ha

lemma minor {i j a b : Site m} (h : i < j) (k : a < b) :
    G i b * G j a ≤ G i a * G j b := by
  have hl := min_order (lp i).le (lp a).le (Llt h).le (Llt k).le
  have hr := min_order (rp j).le (rp b).le (Rlt h).le (Rlt k).le
  have t := mul_le_mul hl hr (mul_nonneg (lt_min (rp j) (rp a)).le
    (lt_min (rp i) (rp b)).le) (mul_nonneg (lt_min (lp i) (lp a)).le
    (lt_min (lp j) (lp b)).le)
  have u := div_le_div_of_nonneg_right t (show 0 ≤ ((m:ℝ)+2)^2 by positivity)
  unfold G
  rw [div_mul_div_comm,div_mul_div_comm, ←pow_two]
  convert u using 1 <;> ring

lemma left (i : Site m) : G i 0 = R i / ((m:ℝ)+2) := by
  have h0 : L (0 : Site m) ≤ L i := by simp [L]
  have h1 : R i ≤ R (0 : Site m) := by simp [R]
  unfold G
  rw [min_eq_right h0, min_eq_left h1]
  simp [L]
lemma right (i : Site m) : G i (Fin.last m) = L i / ((m:ℝ)+2) := by
  have hi : (i.val:ℝ) ≤ (m:ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have h0 : L i ≤ L (Fin.last m) := by simpa [L] using hi
  have h1 : R (Fin.last m) ≤ R i := by simp only [R,Fin.val_last]; linarith
  unfold G
  rw [min_eq_left h0, min_eq_right h1]
  simp [R]
lemma strict_minor {i j : Site m} (h : i < j) :
    G i (Fin.last m) * G j 0 < G i 0 * G j (Fin.last m) := by
  rw [mul_comm (G i 0)]
  apply mul_lt_mul_of_pos_of_nonneg' _ _ (Gpos _ _) (Gpos _ _).le
  · rw [right,right]
    exact div_lt_div_of_pos_right (Llt h) (by positivity)
  · rw [left,left]
    exact div_le_div_of_nonneg_right (Rlt h).le (by positivity)

def step (f : Site m → ℝ) (i : Site m) := ∑ a, G i a * f a
def det (f g : Site m → ℝ) (a b : Site m) := f a * g b - f b * g a
lemma identity (i j : Site m) (f g : Site m → ℝ) :
    2 * det (step f) (step g) i j =
    ∑ a, ∑ b, det (G i) (G j) a b * det f g a b := by
  let T := fun a b => G i a * f a * (G j b * g b) - G j a * f a * (G i b * g b)
  have ht : det (step f) (step g) i j = ∑ a, ∑ b, T a b := by
    unfold det step T
    simp only [sum_sub_distrib, sum_mul_sum]
  rw [two_mul, ht]
  conv_lhs => lhs; rw [sum_comm (f:=T)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  unfold det T
  ring

lemma spread {f g : Site m → ℝ}
    (h : ∀ a b, a < b → 0 ≤ det f g a b)
    (h' : 0 < det f g 0 (Fin.last m)) {i j : Site m} (ij : i < j) :
    0 < det (step f) (step g) i j := by
  have aux (a b : Site m) : 0 ≤ det (G i) (G j) a b * det f g a b := by
    rcases lt_trichotomy a b with ab|ab|ab
    · exact mul_nonneg (sub_nonneg.mpr (minor ij ab)) (h a b ab)
    · subst b; simp [det]
    · have z := mul_nonneg (sub_nonneg.mpr (minor ij ab)) (h b a ab)
      unfold det at *
      convert z using 1; ring
  have p : 0 < 2 * det (step f) (step g) i j := by
    rw [identity]
    refine sum_pos' (fun a _ => sum_nonneg (fun b _ => aux a b)) ?_
    refine ⟨0, mem_univ _, sum_pos' (fun b _ => aux 0 b) ?_⟩
    exact ⟨Fin.last m, mem_univ _, mul_pos (sub_pos.mpr (strict_minor ij)) h'⟩
  linarith only [p]

def first (i : Site m) : ℝ := if i = 0 then 1 else 0
lemma first_order {g : Site m → ℝ} (hg : ∀ a, 0 ≤ g a)
    (a b : Site m) (ab : a < b) : 0 ≤ det first g a b := by
  have h : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) ab).ne'
  simp only [det,first,if_neg h,zero_mul,sub_zero]
  split
  · simpa using hg b
  · simp

theorem strict_order {g : Site m → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hl : 0 < g (Fin.last m)) (k : ℕ) {i j : Site m} (ij : i < j) :
    0 < det (step^[k+1] first) (step^[k+1] g) i j := by
  have hlast : (0 : Site m) < Fin.last m :=
    lt_of_le_of_lt (Fin.zero_le i) (lt_of_lt_of_le ij (Fin.le_last _))
  induction k generalizing i j with
  | zero =>
    apply spread (first_order hg) _ ij
    simpa [det,first,hlast.ne'] using hl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step _ g]
    exact spread (fun _ _ h => (ih h).le) (ih hlast) ij

lemma positive_image {g : Site m → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hl : 0 < g (Fin.last m)) (k : ℕ) (i : Site m) :
    0 < (step^[k+1] g) i := by
  induction k generalizing i with
  | zero =>
    exact sum_pos' (fun a _ => mul_nonneg (Gpos i a).le (hg a))
      ⟨Fin.last m, mem_univ _, mul_pos (Gpos i _) hl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact sum_pos' (fun a _ => (mul_pos (Gpos i a) (ih a)).le)
      ⟨Fin.last m, mem_univ _, mul_pos (Gpos i _) (ih _)⟩

/-- All positive powers of the path Green matrix distinguish transverse
sites by a strictly decreasing ratio of two entries. -/
theorem ratio {g : Site m → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hl : 0 < g (Fin.last m)) (k : ℕ) {i j : Site m} (ij : i < j) :
    (step^[k+1] first) j / (step^[k+1] g) j <
    (step^[k+1] first) i / (step^[k+1] g) i :=
  (div_lt_div_iff₀ (positive_image hg hl k j) (positive_image hg hl k i)).mpr
    (sub_pos.mp (strict_order hg hl k ij))

#print axioms ratio
end
end PathOrder

noncomputable section
namespace PathOrder
open Finset
variable {m : ℕ}
def kernel (N x y : ℝ) : ℝ := min x y * min (N-x) (N-y) / N
lemma ker (i j : Site m) : G i j = kernel (m+2 : ℝ) (L i) (L j) := by
  unfold G kernel R L
  rw [show (m:ℝ)+2-(i.val+1) = (m:ℝ)+1-i.val by ring,
      show (m:ℝ)+2-(j.val+1) = (m:ℝ)+1-j.val by ring]
lemma linearLeft {N x y : ℝ} (h : x ≤ y) : kernel N x y = x*(N-y)/N := by
  unfold kernel
  rw [min_eq_left h,min_eq_right (sub_le_sub_left h N)]
lemma linearRight {N x y : ℝ} (h : y ≤ x) : kernel N x y = y*(N-x)/N := by
  unfold kernel
  rw [min_eq_right h,min_eq_left (sub_le_sub_left h N)]
lemma jump (i j : Site m) :
    2 * G i j - kernel ((m:ℝ)+2) (L i - 1) (L j) -
      kernel ((m:ℝ)+2) (L i + 1) (L j) = if i = j then 1 else 0 := by
  rw [ker]
  rcases lt_trichotomy i j with h|h|h
  · have u : L i+1 ≤ L j := by unfold L; exact_mod_cast (show i.val+1+1 ≤ j.val+1 by have hh := Fin.lt_def.mp h; omega)
    rw [if_neg h.ne,linearLeft (Llt h).le,linearLeft (by linarith : L i-1 ≤ L j),linearLeft u]
    ring
  · subst j
    rw [if_pos rfl,linearLeft le_rfl,linearLeft (by linarith : L i-1 ≤ L i),
      linearRight (by linarith : L i ≤ L i+1)]
    have hn : 0 < (m:ℝ)+2 := by positivity
    field_simp
    ring
  · have u : L j ≤ L i-1 := by
      have h' : L j+1 ≤ L i := by unfold L; exact_mod_cast (show j.val+1+1 ≤ i.val+1 by have hh := Fin.lt_def.mp h; omega)
      linarith
    rw [if_neg h.ne',linearRight (Llt h).le,linearRight u,linearRight (by linarith : L j ≤ L i+1)]
    ring

def ext (f : Site m → ℝ) (x : ℝ) :=
    ∑ j, kernel ((m:ℝ)+2) x (L j) * f j

theorem interp (f : Site m → ℝ) (i : Site m) : ext f (L i) = step f i := by
  simp only [step,ext,ker]

theorem boundary (f : Site m → ℝ) : ext f 0 = 0 ∧ ext f ((m:ℝ)+2) = 0 := by
  unfold ext
  constructor <;> apply sum_eq_zero <;> intro j _
  · rw [linearLeft (lp j).le];simp
  · have hj : L j ≤ (m:ℝ)+2 := by unfold L; linarith [show (j.val:ℝ)<(m:ℝ)+1 by exact_mod_cast j.isLt]
    rw [linearRight hj];simp

theorem inverse (f : Site m → ℝ) (i : Site m) :
    2 * ext f (L i) - ext f (L i - 1) - ext f (L i + 1) = f i := by
  rw [interp]
  unfold step ext
  rw [mul_sum, ←sum_sub_distrib, ←sum_sub_distrib]
  calc
    _ = ∑ j, (if i = j then 1 else (0:ℝ)) * f j := by
      apply sum_congr rfl
      intro j _
      rw [← jump]
      ring
    _ = f i := by simp

#print axioms inverse
end PathOrder

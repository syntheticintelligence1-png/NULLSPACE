import Center
import CenterFinish
import Mirror
import CosDiff
import AllSizes

/-!
# Uniform control of every vertical edge in an interior square

Use the separated Green estimates at the two vertical sides and
reciprocity on the other two. The control assumption counts both
positive and negative boundary weights.
-/
namespace Blind
open Grid
noncomputable section

theorem block_bound {m D x y : ℕ} (hm : 3 ≤ m) (hD : m+1 ≤ 8*D)
    (hx : D ≤ x) (hx' : x+D ≤ m) (hy : D ≤ y) (hy' : y+1+D ≤ m)
    {u : Grid.Field} (hu : Grid.Controlled m u 1) :
    |Grid.drop (.Vt x y) u| ≤ 300/((m:ℝ)+1) := by
  let v := vertical m x y (dc m) (ratio m)
  have h₁ : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |v i j| ≤ 100/((m:ℝ)+1) :=
    fun _ hi _ hj => center_values hm (bands m) (dc_diff m) hx hx' hD (by omega) hi hj
  have h₂ : ∀ i < m, ∀ j, (j=0 ∨ j=m) →
      |v (i+1) j - v i j| ≤ 200/((m:ℝ)+1)^2 := by
    intro i hi j hj
    unfold v
    rw [cross (by omega) (bands m) (by omega) (by omega) hi (by omega),
      center_swap m j i (y+1),center_swap m j i y,abs_sub_comm]
    exact center_steps hm (bands m) (dc_diff m) hy hy' hD hi hj (by omega)
  have h₃ (i j : ℕ) (h : Rim m i j) : |v i j| ≤ 300/((m:ℝ)+1) := by
    let s : Node m := (⟨i,Nat.lt_succ_of_le h.1⟩, ⟨j,Nat.lt_succ_of_le h.2.1⟩)
    exact (center_rim h₁ h₁
      (by intros; rw [sub_self,abs_zero]; positivity) h₂ h₂
      (by intros; rw [sub_self,abs_zero]; positivity) s h).1
  rw [←dipole_eq (by omega) (bands m) (by omega) (by omega), symmE]
  exact (hu v _ (by positivity) h₃).trans_eq (one_mul _)

#print axioms block_bound
end
end Blind

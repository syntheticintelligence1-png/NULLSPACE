import Coupling

/-!
# Reciprocity and reflection for a pair of vertical dipoles

Swapping axes preserves the energy. Reflection of the source and the
observation point preserves the one-dimensional Green kernel.
-/
noncomputable section
namespace Blind
open Grid
variable {m x y i j : ℕ} {C : ℕ → ℕ → ℝ} {t r : ℕ → ℝ}

def swapXY (u : Grid.Field) : Grid.Field := fun i j => u j i

theorem swap_energy (u v : Grid.Field) :
    E m (swapXY u) v = E m u (swapXY v) := by
  simp only [E,swapXY]
  rw [add_comm]
  rfl

theorem dipole_eq (hm : 0 < m) (H : Bands m C t r) (hx : x ≤ m) (hy : y < m)
    (u : Grid.Field) : E m (vertical m x y C r) u = drop (.Vt x y) u :=
  vertical_energy hm hx hy C t r H.hr H.hu H.htr H.eigen H.complete u

theorem cross (hm : 0 < m) (H : Bands m C t r)
    (hx : x ≤ m) (hy : y < m) (hi : i < m) (hj : j ≤ m) :
    vertical m x y C r (i+1) j - vertical m x y C r i j =
    vertical m j i C r (y+1) x - vertical m j i C r y x := by
  change drop (.Vt j i) (swapXY (vertical m x y C r)) =
    drop (.Vt x y) (swapXY (vertical m j i C r))
  rw [← dipole_eq hm H hj hi, ← dipole_eq hm H hx hy, ← swap_energy, symmE]

theorem mirror_point (m y j : ℕ) (hx : x ≤ m) (hi : i ≤ m)
    (C : ℕ → ℕ → ℝ) (r : ℕ → ℝ) :
    vertical m (m-x) y C r (m-i) j = vertical m x y C r i j := by
  unfold vertical
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hk := green_reflect (r a) (Nat.lt_succ_of_le hx) (Nat.lt_succ_of_le hi)
  change green (r a) (m+1) (m-x) (m-i) = green (r a) (m+1) x i at hk
  rw [hk]

theorem mirror_resistance (hm : 0 < m) (H : Bands m C t r)
    (hx : x ≤ m) (hy : y < m) :
    drop (.Vt (m-x) y) (vertical m (m-x) y C r) =
    drop (.Vt x y) (vertical m x y C r) ∧
    0 ≤ drop (.Vt x y) (vertical m x y C r) ∧
    drop (.Vt x y) (vertical m x y C r) ≤ 3/4 := by
  constructor
  · simp only [drop, mirror_point m y _ hx hx]
  · obtain ⟨p,hp,hl,hr,_⟩ := grid_dipole hm (e:=.Vt x y) ⟨hx,hy⟩ (d:=1)
      (by norm_num) le_rfl
    rw [← hp, symmE, dipole_eq hm H hx hy]
    exact ⟨hl,hr⟩

#print axioms cross
#print axioms mirror_resistance
end Blind

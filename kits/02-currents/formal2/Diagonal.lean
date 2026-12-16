import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Generic two-drive extraction in reference coordinates

There is one physical return electrode plus a finite set of nonreference
electrodes I. The latter electrodes receive currents u and v on the two
applications. The return carries minus the sum on each application. A
diagonal perturbation has return entry s and all other entries t.
-/

noncomputable section
namespace Electrode.Diagonal

variable {I : Type*} [Fintype I]
abbrev Vec (I : Type*) := I → ℝ
abbrev Obs (I : Type*) := Vec I × Vec I
abbrev Param (I : Type*) := ℝ × Vec I

def column (u : Vec I) (s : ℝ) (t : Vec I) : Vec I :=
  fun i => t i * u i + s * ∑ j, u j

def inject (u v : Vec I) (p : Param I) : Obs I :=
  (column u p.1 p.2, column v p.1 p.2)

def det (u v : Vec I) (j : I) : ℝ :=
  v j * (∑ l, u l) - u j * (∑ l, v l)

def pivot (u v : Vec I) (j : I) (y : Obs I) : ℝ :=
  (v j * y.1 j - u j * y.2 j) / det u v j

def strip (u w : Vec I) (s : ℝ) (i : I) : ℝ :=
  (w i - s * ∑ l, u l) / u i

def recover (u v : Vec I) (j : I) (y : Obs I) : Param I :=
  let s := pivot u v j y
  (s, fun i => if u i = 0 then strip v y.2 s i else strip u y.1 s i)

def project (u v : Vec I) (j : I) (y : Obs I) : Obs I :=
  y - inject u v (recover u v j y)

variable (u v : Vec I) (j : I)

theorem pivot_shift (hj : det u v j ≠ 0) (y : Obs I) (p : Param I) :
    pivot u v j (y + inject u v p) = pivot u v j y + p.1 := by
  simp only [pivot, inject, column, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  field_simp
  unfold det
  ring

theorem strip_shift (w : Vec I) (s : ℝ) (p : Param I) (i : I) (hi : u i ≠ 0) :
    strip u (w + column u p.1 p.2) (s + p.1) i = strip u w s i + p.2 i := by
  simp only [strip, Pi.add_apply, column]
  field_simp
  ring

/-- Any physical diagonal shift changes the extraction by that exact shift. -/
theorem recover_shift (hj : det u v j ≠ 0) (active : ∀ i, u i ≠ 0 ∨ v i ≠ 0)
    (y : Obs I) (p : Param I) :
    recover u v j (y + inject u v p) = recover u v j y + p := by
  unfold recover
  rw [pivot_shift u v j hj]
  apply Prod.ext
  · rfl
  · funext i
    simp only [Prod.snd_add, Pi.add_apply, inject]
    by_cases h : u i = 0
    · rw [if_pos h, if_pos h]
      exact strip_shift v _ _ p i ((active i).resolve_left (not_not.mpr h))
    · rw [if_neg h, if_neg h]
      exact strip_shift u _ _ p i h

theorem left_inverse (hj : det u v j ≠ 0) (active : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    Function.LeftInverse (recover u v j) (inject u v) := by
  intro p
  have h : recover u v j 0 = 0 := by
    apply Prod.ext
    · simp [recover, pivot]
    · funext i
      simp [recover,pivot,strip]
  simpa only [zero_add,h] using recover_shift u v j hj active 0 p

theorem injective (hj : det u v j ≠ 0) (active : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    Function.Injective (inject u v) :=
  (left_inverse u v j hj active).injective

theorem inject_add (p q : Param I) :
    inject u v (p+q) = inject u v p + inject u v q := by
  apply Prod.ext
  · funext i
    simp [inject, column, add_mul]
    ring
  · funext i
    simp [inject, column, add_mul]
    ring

theorem project_shift (hj : det u v j ≠ 0) (active : ∀ i, u i ≠ 0 ∨ v i ≠ 0)
    (y : Obs I) (p : Param I) :
    project u v j (y + inject u v p) = project u v j y := by
  unfold project
  rw [recover_shift u v j hj active, inject_add, add_sub_add_right_eq_sub]

/-- Equality after projection is exactly equality modulo the diagonal shifts. -/
theorem project_eq_iff (hj : det u v j ≠ 0) (active : ∀ i, u i ≠ 0 ∨ v i ≠ 0)
    (y w : Obs I) :
    project u v j y = project u v j w ↔ ∃ p, y = w + inject u v p := by
  constructor
  · intro h
    refine ⟨recover u v j y - recover u v j w, ?_⟩
    have hh := inject_add u v (recover u v j y - recover u v j w) (recover u v j w)
    rw [sub_add_cancel] at hh
    have ha : inject u v (recover u v j y - recover u v j w) =
        inject u v (recover u v j y) - inject u v (recover u v j w) :=
      (eq_sub_iff_add_eq).mpr hh.symm
    rw [ha]
    unfold project at h
    calc
      y = w - inject u v (recover u v j w) + inject u v (recover u v j y) :=
        sub_eq_iff_eq_add.mp h
      _ = _ := by abel
  · rintro ⟨p,rfl⟩
    exact project_shift u v j hj active w p

theorem pivot_error (y w : Obs I) {η : ℝ}
    (h1 : ∀ i, |y.1 i - w.1 i| ≤ η) (h2 : ∀ i, |y.2 i - w.2 i| ≤ η) :
    |pivot u v j y - pivot u v j w| ≤ (|v j| + |u j|)*η/|det u v j| := by
  unfold pivot
  rw [← sub_div, abs_div, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h1 j) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h2 j) (abs_nonneg _))

theorem strip_error (a b : Vec I) (s t : ℝ) (i : I) {η ε : ℝ}
    (h : |a i - b i| ≤ η) (he : |s-t| ≤ ε) :
    |strip u a s i - strip u b t i| ≤ (η + ε * |∑ l, u l|) / |u i| := by
  unfold strip
  rw [← sub_div, abs_div, sub_sub_sub_comm, ← sub_mul]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_right he (abs_nonneg _))

end Electrode.Diagonal
#print axioms Electrode.Diagonal.recover_shift
#print axioms Electrode.Diagonal.left_inverse
#print axioms Electrode.Diagonal.injective
#print axioms Electrode.Diagonal.project_eq_iff
#print axioms Electrode.Diagonal.pivot_error
#print axioms Electrode.Diagonal.strip_error

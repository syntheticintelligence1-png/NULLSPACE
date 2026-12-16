import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A two-drive projection and a left inverse of the diagonal part

The operator below models each voltage as the sum of an interior term,
a contact drop proportional to the prescribed current, and a common
voltage reference. The two voltage references need not be equal. In
the finite-disk application the interior term includes the small
contact-dependent remainder. This module removes the diagonal term only.
-/

noncomputable section
namespace Electrode.Two
variable {I : Type*}

abbrev Vector (I : Type*) := I → ℝ

/-- The reference r may be different for every current application. -/
def raw (W J d : Vector I) (r : ℝ) : Vector I :=
  fun i => W i + J i * d i + r

/-- b and c have zero applied current under drives 2 and 1 respectively. -/
def test (b c x : I) (t : ℝ) (u v : Vector I) : ℝ :=
  v x - v b - t * (u x - u c)

/-- The contact term cancels even if the receiver current is small. -/
theorem cancel (b c x : I) (t : ℝ) (u v J K d : Vector I) (r s : ℝ)
    (hc : J c = 0) (hb : K b = 0) (hx : K x = t * J x) :
    test b c x t (raw u J d r) (raw v K d s) = test b c x t u v := by
  unfold test raw
  rw [hc,hb,hx]
  ring

/-- Pointwise noise bounds allow dependent and adversarial errors. -/
theorem test_error (b c x : I) (t : ℝ) (u v u' v' : Vector I)
    {η : ℝ} (hu : ∀ i, |u i - u' i| ≤ η) (hv : ∀ i, |v i - v' i| ≤ η) :
    |test b c x t u v - test b c x t u' v'| ≤ 2*(1+|t|)*η := by
  have h : test b c x t u v - test b c x t u' v' =
      ((v x-v' x) - (v b-v' b)) - t*((u x-u' x) - (u c-u' c)) := by
    unfold test
    ring
  rw [h]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have h₁ := (abs_sub _ _).trans (add_le_add (hv x) (hv b))
  have h₂ := (abs_sub _ _).trans (add_le_add (hu x) (hu c))
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg t))).trans_eq
    (by ring)

/-- A chosen nonzero current isolates one diagonal entry after subtracting
a reference electrode carrying zero applied current. -/
def read (p i : I) (J W : Vector I) := (W i - W p) / J i

theorem recover (p i : I) (W J d : Vector I) (r : ℝ) (hp : J p = 0) (hi : J i ≠ 0) :
    read p i J (raw W J d r) = d i + read p i J W := by
  unfold read raw
  rw [hp]
  field_simp
  ring

theorem read_error (p i : I) (u u' J : Vector I) {η : ℝ}
    (h : ∀ j, |u j - u' j| ≤ η) :
    |read p i J u - read p i J u'| ≤ 2*η/|J i| := by
  unfold read
  rw [← sub_div, abs_div, sub_sub_sub_comm]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans ((add_le_add (h i) (h p)).trans_eq (two_mul η).symm))
    (abs_nonneg _)

/-- Choose the first drive at sites where it is active, otherwise the second.
One of the two must be active at every electrode. -/
def diagonal (b c : I) (J K u v : Vector I) : Vector I :=
  fun i => if J i = 0 then read b i K v else read c i J u

theorem diagonal_signal (b c : I) (J K d u v : Vector I) (r s : ℝ)
    (hc : J c = 0) (hb : K b = 0)
    (covers : ∀ i, J i ≠ 0 ∨ K i ≠ 0) :
    diagonal b c J K (raw u J d r) (raw v K d s) = d + diagonal b c J K u v := by
  funext i
  simp only [diagonal, Pi.add_apply]
  by_cases hi : J i = 0
  · rw [if_pos hi, if_pos hi]
    exact recover b i v K d s hb ((covers i).resolve_left (not_not.mpr hi))
  · rw [if_neg hi, if_neg hi]
    exact recover c i u J d r hc hi

theorem diagonal_left_inverse (b c : I) (J K d : Vector I) (r s : ℝ)
    (hc : J c = 0) (hb : K b = 0)
    (covers : ∀ i, J i ≠ 0 ∨ K i ≠ 0) :
    diagonal b c J K (raw 0 J d r) (raw 0 K d s) = d := by
  rw [diagonal_signal b c J K d 0 0 r s hc hb covers]
  funext i
  simp [diagonal, read]

theorem diagonal_error [Fintype I] (b c : I) (J K u v u' v' : Vector I)
    {η τ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (hu : ∀ i, |u i - u' i| ≤ η) (hv : ∀ i, |v i - v' i| ≤ η)
    (active : ∀ i, τ ≤ if J i = 0 then |K i| else |J i|) :
    dist (diagonal b c J K u v) (diagonal b c J K u' v') ≤ 2*η/τ := by
  have h2 : 0 ≤ 2*η := by linarith
  apply (dist_pi_le_iff (div_nonneg h2 hτ.le)).mpr
  intro i
  have h := active i
  rw [Real.dist_eq]
  simp only [diagonal]
  by_cases hi : J i = 0
  · rw [if_pos hi] at h
    rw [if_pos hi,if_pos hi]
    exact (read_error b i v v' K hv).trans (div_le_div_of_nonneg_left h2 hτ h)
  · rw [if_neg hi] at h
    rw [if_neg hi,if_neg hi]
    exact (read_error c i u u' J hu).trans (div_le_div_of_nonneg_left h2 hτ h)

end Electrode.Two
#print axioms Electrode.Two.cancel
#print axioms Electrode.Two.test_error
#print axioms Electrode.Two.diagonal_signal
#print axioms Electrode.Two.diagonal_left_inverse
#print axioms Electrode.Two.diagonal_error

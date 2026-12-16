import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Eliminating diagonal series contacts and a common bulk scale

These identities assume a transfer law, not a continuum electrode model.
The test and anchor may use different pointwise multipliers. In an
experiment all four patterns of each triple must be admissible, in
particular balanced. The algebra works for arbitrary real vectors.
-/

noncomputable section
namespace ContactCommutator

abbrev Pattern (I : Type*) := I → ℝ
abbrev Transfer (I : Type*) := Pattern I → Pattern I → ℝ

/-- The two measurements use (m f, g) and (f, m g). -/
structure Probe (I : Type*) where
  m : Pattern I
  f : Pattern I
  g : Pattern I

variable {I : Type*}

/-- Pointwise multiplication by a shared mask. -/
def mask (m f : Pattern I) : Pattern I := fun i => m i * f i

def comm (T : Transfer I) (p : Probe I) : ℝ :=
  T (mask p.m p.f) p.g - T p.f (mask p.m p.g)

/-- A single fault contributes a scaled outer product. -/
def rankOne (d : Pattern I → ℝ) : Transfer I := fun b w => d b * d w

/-- Clear the common scale by cross multiplication against anchor q.
    No division is performed. A useful anchor has nonzero comm B q. -/
def project (B T : Transfer I) (p q : Probe I) : ℝ :=
  comm B q * comm T p - comm B p * comm T q

variable [Fintype I]

def series (r : Pattern I) : Transfer I :=
  fun b w => ∑ i, r i * b i * w i

/-- The same contact values and bulk scale apply to every transfer
    within a scenario. -/
def raw (B : Transfer I) (a h : ℝ) (r : Pattern I) (d : Pattern I → ℝ) :
    Transfer I :=
  fun b w => a * B b w + h * rankOne d b w + series r b w

theorem series_zero (r : Pattern I) (p : Probe I) : comm (series r) p = 0 := by
  unfold comm series mask
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cancel_series (B : Transfer I) (a h : ℝ) (r : Pattern I)
    (d : Pattern I → ℝ) (p : Probe I) :
    comm (raw B a h r d) p = a * comm B p + h * comm (rankOne d) p := by
  have hz := sub_eq_zero.mp (series_zero r p)
  unfold comm raw
  rw [hz]
  ring

theorem cancel_both (B : Transfer I) (a h : ℝ) (r : Pattern I)
    (d : Pattern I → ℝ) (p q : Probe I) :
    project B (raw B a h r d) p q = h * project B (rankOne d) p q := by
  unfold project
  rw [cancel_series, cancel_series]
  ring

/-- Contact values and common bulk multipliers may differ across the
    two candidate scenarios. The fault amplitudes remain in the data. -/
theorem compare_scenarios (B : Transfer I) (a a' h h' : ℝ) (r r' : Pattern I)
    (d d' : Pattern I → ℝ) (p q : Probe I) :
    project B (raw B a h r d) p q - project B (raw B a' h' r' d') p q =
    h * project B (rankOne d) p q - h' * project B (rankOne d') p q := by
  rw [cancel_both, cancel_both]

omit [Fintype I] in
/-- If each of the two scalar transfers at a probe has error at most η,
    the resulting commutator has error at most 2η. -/
theorem comm_error (T T' : Transfer I) (p : Probe I) (η : ℝ)
    (hf : |T (mask p.m p.f) p.g - T' (mask p.m p.f) p.g| ≤ η)
    (hg : |T p.f (mask p.m p.g) - T' p.f (mask p.m p.g)| ≤ η) :
    |comm T p - comm T' p| ≤ 2 * η := by
  unfold comm
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hf hg).trans_eq (two_mul η).symm)

omit [Fintype I] in
/-- Anchor-weighted transfer error, with the known B held fixed. -/
theorem project_error (B T T' : Transfer I) (p q : Probe I) (η : ℝ)
    (hp : |comm T p - comm T' p| ≤ 2 * η)
    (hq : |comm T q - comm T' q| ≤ 2 * η) :
    |project B T p q - project B T' p q| ≤ 2 * η * (|comm B q| + |comm B p|) := by
  unfold project
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |comm B q| * (2 * η) + |comm B p| * (2 * η) :=
      add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ = _ := by ring

end ContactCommutator

#print axioms ContactCommutator.compare_scenarios
#print axioms ContactCommutator.comm_error
#print axioms ContactCommutator.project_error

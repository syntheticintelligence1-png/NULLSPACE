import Stability
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UniformSpace.Real

/-!
# Unbounded independent contact parameters with the maximum norm

Each electrode has its own closed lower ray. Clipping to these rays is
a nonexpansive retraction. A physical lower endpoint may also vary with
the body. The extension lemma applies to the remainder terms only.
-/

noncomputable section
namespace Electrode.Box

variable {I : Type*} [Fintype I]

abbrev Domain (l : I → ℝ) := ↥(Set.Ici l)

def lift (l v : I → ℝ) : I → ℝ := fun i => max (v i) (l i)

omit [Fintype I] in
theorem lift_le (l v : I → ℝ) : l ≤ lift l v := fun _ => le_max_right _ _

omit [Fintype I] in
theorem lift_fixes {l v : I → ℝ} (h : l ≤ v) : lift l v = v :=
  funext fun i => max_eq_left (h i)

theorem lift_nonexp (l v w : I → ℝ) :
    dist (lift l v) (lift l w) ≤ dist v w := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h := dist_le_pi_dist v w i
  rw [Real.dist_eq] at h ⊢
  exact (abs_max_sub_max_le_abs _ _ _).trans h

theorem lift_change (l l' v w : I → ℝ) :
    dist (lift l v) (lift l' w) ≤ dist v w + dist l l' := by
  refine (dist_triangle _ (lift l w) _).trans (add_le_add (lift_nonexp _ _ _) ?_)
  have h := lift_nonexp w l l'
  have flip (a b : I → ℝ) : lift a b = lift b a := funext fun _ => max_comm _ _
  rw [flip w l, flip w l'] at h
  exact h

def clamp (l : I → ℝ) : Clamp (Domain l) (I → ℝ) where
  embed := Subtype.val
  clip v := ⟨lift l v, lift_le _ _⟩
  iso := fun _ _ => rfl
  fixes z := Subtype.ext (lift_fixes z.property)
  nonexp := lift_nonexp l

omit [Fintype I] in
theorem complete (l : I → ℝ) : CompleteSpace (Domain l) :=
  isClosed_Ici.completeSpace_coe

omit [Fintype I] in
theorem inhabited_domain (l : I → ℝ) : Nonempty (Domain l) := ⟨⟨l, Set.mem_Ici.mpr le_rfl⟩⟩

/-- Assume the physical remainder satisfies a two-variable bound only on
actual physical contact vectors. Precomposition with clipping extends that
estimate to all contact vectors. The diagonal term itself is kept separate. -/
theorem extend {X E : Type*} [MetricSpace X] [MetricSpace E]
    (floor : X → I → ℝ) (p : X → (I → ℝ) → E)
    {a b c : ℝ} (hb : 0 ≤ b)
    (hl : ∀ x y, dist (floor x) (floor y) ≤ c * dist x y)
    (hp : ∀ x y z w, floor x ≤ z → floor y ≤ w →
      dist (p x z) (p y w) ≤ a * dist x y + b * dist z w)
    (x y : X) (z w : I → ℝ) :
    dist (p x (lift (floor x) z)) (p y (lift (floor y) w)) ≤
      (a + b*c) * dist x y + b * dist z w := by
  have h := (lift_change (floor x) (floor y) z w).trans (add_le_add le_rfl (hl x y))
  have h0 := hp x y _ _ (lift_le _ z) (lift_le _ w)
  exact h0.trans (by linarith only [mul_le_mul_of_nonneg_left h hb])

end Electrode.Box
#print axioms Electrode.Box.clamp
#print axioms Electrode.Box.complete
#print axioms Electrode.Box.inhabited_domain
#print axioms Electrode.Box.extend

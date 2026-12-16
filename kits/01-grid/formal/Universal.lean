import AllSizes

/-!
# Sparse ordinary resistance measurements

Terminals can be anywhere. Pairs may repeat. For any prescribed k pairs
the conclusion uses directly the differences between measured voltages
at unit current, with existence and a bound for every Kirchhoff solution.
-/
noncomputable section
namespace Blind
open Grid Finset
variable {m k : ℕ}
set_option maxHeartbeats 1600000

def PairSolution (s t : Node m) (e : Edge) (d : ℝ) (w : Grid.Field) : Prop :=
  ∀ v, E m w v - d * drop e w * drop e v = volt s t v

def PairClose (s t : Fin k → Node m) (e f : Edge) (d d' z : ℝ) : Prop :=
  ∀ j, (∃ w w', PairSolution (s j) (t j) e d w ∧ PairSolution (s j) (t j) f d' w') ∧
    (∀ w w', PairSolution (s j) (t j) e d w → PairSolution (s j) (t j) f d' w' →
      |volt (s j) (t j) w - volt (s j) (t j) w'| < z)

lemma voltage_close {s t : Fin k → Node m} {u : Fin k → Grid.Field}
    {e f : Edge} {d d' z : ℝ}
    (hu : ∀ j v, E m (u j) v = volt (s j) (t j) v)
    (h : IndistinguishableBelow m u e f d d' z) :
    PairClose s t e f d d' z := by
  intro j
  have eq (a : Edge) (d : ℝ) (w : Grid.Field) :
      PairSolution (s j) (t j) a d w ↔ Responds m a d (u j) w := by
    simp only [PairSolution, Responds, hu]
  simp only [eq, ← hu]
  exact h j

lemma dipole_bound (s t : Node m) :
    ∑ i, |MeshEnergy.dipole s t i| ≤ 2 := by
  calc
    _ ≤ ∑ i : Node m, (|(if s = i then (1:ℝ) else 0)| +
        |(if t = i then (1:ℝ) else 0)|) := sum_le_sum fun _ _ => abs_sub _ _
    _ = _ := by simp [apply_ite abs, sum_add_distrib]; norm_num

theorem ordinary_from_bands {C : ℕ → ℕ → ℝ} {t r : ℕ → ℝ}
    (H : Bands m C t r) (hd : 0 < radius m k) (s t' : Fin k → Node m) :
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
      PairClose s t' e f 1 1 (800/(radius m k:ℝ)^5) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
        PairClose s t' e g d d' (610/(radius m k:ℝ)^6)) := by
  let S := univ.image (fun i => (s i).1.val) ∪ univ.image (fun i => (t' i).1.val)
  have hs : S.card ≤ 2*k := by
    apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
  let b (j : Fin k) := MeshEnergy.dipole (s j) (t' j)
  let u := fun j => (exists_pair (s j) (t' j)).choose
  have hu (j : Fin k) (v : Grid.Field) : E m (u j) v = volt (s j) (t' j) v :=
    (exists_pair (s j) (t' j)).choose_spec v
  have hu' (j : Fin k) (v : Grid.Field) : E m (u j) v = ∑ i, b j i * sample m v i := by
    rw [hu, ← MeshEnergy.work, show b j = MeshEnergy.dipole (s j) (t' j) by rfl,
      MeshEnergy.dipole_work]
    rfl
  have hb (j : Fin k) : ∑ i, |b j i| ≤ 2 := dipole_bound _ _
  have hsupp (j : Fin k) (i : Node m) (h : b j i ≠ 0) : i.1.val ∈ S := by
    by_cases h1 : s j = i
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,by rw [h1]⟩)
    by_cases h2 : t' j = i
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,by rw [h2]⟩)
    simp [b,MeshEnergy.dipole,h1,h2] at h
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfull,d,d',h1,h2,h3,h4,hpart⟩ :=
    sparse_from_bands H S hs hd b u hu' hb hsupp
  exact ⟨e,f,g,he,hf,hg,hef,heg,voltage_close hu hfull,
    d,d',h1,h2,h3,h4,voltage_close hu hpart⟩

/-- All sizes and all choices of k ordinary terminal pairs. There are
no field, spectral or circuit-solvability assumptions in this theorem. -/
theorem universal_pairs (hd : 0 < radius m k) (s t : Fin k → Node m) :
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
      PairClose s t e f 1 1 (800/(radius m k:ℝ)^5) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
        PairClose s t e g d d' (610/(radius m k:ℝ)^6)) :=
  ordinary_from_bands (bands m) hd s t

#print axioms universal_pairs
end Blind

import CenterPhysical
import Cost

noncomputable section
namespace Blind
open Grid
variable {m : ℕ}

theorem pair_voltage_unique {s t : Node m} {e : Edge} {d : ℝ} {w w' : Grid.Field}
    (h : PairSolution s t e d w) (h' : PairSolution s t e d w') :
    volt s t w = volt s t w' := by
  rw [← h' w, ← h w', symmE]
  ring

/-- A distinct rim pair with a strict separation for every choice of
the potentials satisfying both unit-current equations. -/
def RimGuarantee (m : ℕ) (a z : ℝ) :=
  ∀ (e f : Edge) (d d' : ℝ), Good m e → Good m f → e ≠ f →
    a ≤ d → d ≤ 1 → a ≤ d' → d' ≤ 1 →
    ∃ s t : Node m, Rim m s.1 s.2 ∧ Rim m t.1 t.2 ∧ s ≠ t ∧
      (∃ w w', PairSolution s t e d w ∧ PairSolution s t f d' w') ∧
      (∀ w w', PairSolution s t e d w → PairSolution s t f d' w' →
        z < |volt s t w - volt s t w'|)

theorem rim_guarantee (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    RimGuarantee m a (a/(64*(n m)^3)) := by
  intro e f d d' he hf hne h1 h2 h3 h4
  obtain ⟨s,t,w,w',hs,ht,hst,hw,hw',h⟩ :=
    benchmark hm ha e f d d' he hf hne h1 h2 h3 h4
  refine ⟨s,t,hs,ht,hst,⟨w,w',hw,hw'⟩,?_⟩
  intro v v' hv hv'
  rw [pair_voltage_unique hv hw,pair_voltage_unique hv' hw']
  exact h

/-- The best worst-case separation of ordinary perimeter readings is
of order a/n³, uniformly for 0 < a ≤ 1. The lower bound allows
different severities at the two locations. The upper obstruction already
occurs at the same severity a at both locations. -/
theorem complete_order (hm : 0 < m) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    RimGuarantee m a (a/(64*(n m)^3)) ∧
    ¬RimGuarantee m a (200000000*a/(n m)^3) := by
  refine ⟨rim_guarantee hm ha,?_⟩
  intro h
  obtain ⟨e,f,he,hf,hne,hpair⟩ := center_all_pairs_scaled hm
  obtain ⟨s,t,hs,ht,_,⟨w,w',hw,hw'⟩,hsep⟩ :=
    h e f a a he hf hne le_rfl ha' le_rfl ha'
  have hclose := (hpair a ha.le ha' a ha le_rfl s t hs ht).2 w w' hw hw'
  have hbig := hsep w w' hw hw'
  rw [← mul_div_assoc, mul_comm a] at hclose
  exact (lt_asymm hbig hclose)

#print axioms pair_voltage_unique
#print axioms rim_guarantee
#print axioms complete_order
end Blind

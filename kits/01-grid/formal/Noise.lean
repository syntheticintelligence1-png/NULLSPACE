import Complete
import Cost
/-! Worst-case measurement error. All coordinates may err independently. -/
noncomputable section
namespace Blind
open Grid
variable {m k : ℕ}

def Fits (s t : Fin k → Node m) (e : Edge) (d η : ℝ) (read : Fin k → ℝ) :=
  ∀ j, ∃ w, PairSolution (s j) (t j) e d w ∧ |read j - volt (s j) (t j) w| ≤ η

theorem midpoint {e f : Edge} {s t : Fin k → Node m} {a b δ : ℝ}
    (h : PairClose s t e f a b δ) :
    ∃ read, Fits s t e a (δ/2) read ∧ Fits s t f b (δ/2) read := by
  have hex (j) := (h j).1
  choose u v huv using hex
  refine ⟨fun j => (volt (s j) (t j) (u j) + volt (s j) (t j) (v j))/2,?_,?_⟩
  · intro j
    refine ⟨u j,(huv j).1,?_⟩
    have h0 := abs_lt.mp ((h j).2 _ _ (huv j).1 (huv j).2)
    apply abs_le.mpr; constructor <;> linarith
  · intro j
    refine ⟨v j,(huv j).2,?_⟩
    have h0 := abs_lt.mp ((h j).2 _ _ (huv j).1 (huv j).2)
    apply abs_le.mpr; constructor <;> linarith

theorem ambiguous (hd : 0 < radius m k) (s t : Fin k → Node m) :
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
    (∃ y, Fits s t e 1 (800/(radius m k:ℝ)^5/2) y ∧
          Fits s t f 1 (800/(radius m k:ℝ)^5/2) y) ∧
    (∃ a b y, 1/10 ≤ a ∧ a ≤ 1 ∧ 1/10 ≤ b ∧ b ≤ 1 ∧
          Fits s t e a (610/(radius m k:ℝ)^6/2) y ∧
          Fits s t g b (610/(radius m k:ℝ)^6/2) y) := by
  obtain ⟨e,f,g,he,hf,hg,hef,heg,h1,a,b,ha,ha',hb,hb',h2⟩ := universal_pairs hd s t
  obtain ⟨y,hy,hy'⟩ := midpoint h2
  exact ⟨e,f,g,he,hf,hg,hef,heg,midpoint h1,a,b,y,ha,ha',hb,hb',hy,hy'⟩

def RimFits (m : ℕ) (e : Edge) (d η : ℝ) (read : Node m → Node m → ℝ) :=
  ∀ s t : Node m, Rim m s.1 s.2 → Rim m t.1 t.2 → s ≠ t →
    ∃ w, PairSolution s t e d w ∧ |read s t - volt s t w| ≤ η

theorem rim_unique {e f : Edge} {d d' a : ℝ} (hm : 0 < m)
    (he : Good m e) (hf : Good m f) (ha : 0 < a)
    (hd : a ≤ d) (hd1 : d ≤ 1) (hd' : a ≤ d') (hd1' : d' ≤ 1)
    (read : Node m → Node m → ℝ)
    (h : RimFits m e d (a/(128*(n m)^3)) read)
    (h' : RimFits m f d' (a/(128*(n m)^3)) read) : e = f := by
  by_contra ne
  obtain ⟨s,t,w,w',hs,ht,hst,h1,h2,h3⟩ := benchmark hm ha e f d d' he hf ne hd hd1 hd' hd1'
  obtain ⟨u,hu,hu'⟩ := h s t hs ht hst
  obtain ⟨v,hv,hv'⟩ := h' s t hs ht hst
  rw [pair_voltage_unique h1 hu, pair_voltage_unique h2 hv] at h3
  have h4 := abs_le.mp hu'
  have h5 := abs_le.mp hv'
  rw [show a/(64*(n m)^3) = 2*(a/(128*(n m)^3)) by ring] at h3
  exact (not_le.mpr h3) (abs_le.mpr (by constructor <;> linarith))

#print axioms ambiguous
#print axioms rim_unique
end Blind

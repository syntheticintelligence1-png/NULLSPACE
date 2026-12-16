import Universal
import Pairs

/-! Direct comparison of sparse and complete boundary data.
A sparse experiment can have interior probes. The comparison experiment
is allowed only ordinary boundary pairs. The two rates have different
powers even though each comparison test uses exactly the same current.
-/
noncomputable section
namespace Blind
open Grid
variable {m k : ℕ}
set_option maxHeartbeats 1500000

def FullRimSeparates (m : ℕ) (a z : ℝ) :=
  ∀ (e f : Edge) (d d' : ℝ), Good m e → Good m f → e ≠ f →
  a ≤ d → d ≤ 1 → a ≤ d' → d' ≤ 1 →
  ∃ (s t : Node m) (w w' : Grid.Field),
    Rim m s.1 s.2 ∧ Rim m t.1 t.2 ∧ s ≠ t ∧
    PairSolution s t e d w ∧ PairSolution s t f d' w' ∧
    z < |volt s t w - volt s t w'|

theorem benchmark (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    FullRimSeparates m a (a/(64*(n m)^3)) := by
  intro e f d d' he hf hne hd hd1 hd' hd1'
  have hn := npos m
  obtain ⟨s,t,u,w,w',hs,ht,hst,_,hw,hw',h⟩ := physicalPair hm he hf hne
    (ha.le.trans hd) hd1 (ha.le.trans hd') hd1'
    (show 0 ≤ a/(64*(n m)^3) by positivity)
    (by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ (n m)^3 by positivity),
          mul_pos ha (show 0 < (n m)^3 by positivity)])
  exact ⟨s,t,w,w',hs,ht,hst,hw,hw',h⟩

lemma relax {s t : Fin k → Node m} {e f : Edge} {d d' z Z : ℝ}
    (h : PairClose s t e f d d' z) (hle : z ≤ Z) : PairClose s t e f d d' Z :=
  fun j => ⟨(h j).1, fun w w' a b => ((h j).2 w w' a b).trans_le hle⟩

def scale (k : ℕ) := 5*(2*(k:ℝ)+1)
lemma width (hm : 0 < m) (hd : 0 < radius m k) :
    n m ≤ scale k * (radius m k:ℝ) := by
  have hv := radius_lower (k:=k) hm
  have H : m + 1 ≤ 5*(2*k+1)*radius m k := by
    nlinarith [show 1 ≤ radius m k from hd]
  unfold n scale
  exact_mod_cast H

/-- If c n² ≥ 51200 (5(2k+1))⁵ then even interior k-pair tests
fail to retain a fraction c of the complete boundary separation.
The companion bound for unknown severity uses c' n³ and power six.
The input width assumption is just that the integer radius is positive. -/
theorem fraction_barrier (hm : 0 < m) (hd : 0 < radius m k)
    (s t : Fin k → Node m) {c c' : ℝ}
    (h5 : 51200*(scale k)^5 ≤ c*(n m)^2)
    (h6 : 390400*(scale k)^6 ≤ c'*(n m)^3) :
    FullRimSeparates m 1 (1/(64*(n m)^3)) ∧
    FullRimSeparates m (1/10) ((1/10)/(64*(n m)^3)) ∧
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
      PairClose s t e f 1 1 (c*(1/(64*(n m)^3))) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
         PairClose s t e g d d' (c'*((1/10)/(64*(n m)^3)))) := by
  have hn := npos m
  have hr : (0:ℝ) < radius m k := by exact_mod_cast hd
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfull,d,d',h1,h2,h3,h4,hpart⟩ :=
    universal_pairs hd s t
  refine ⟨benchmark hm (by norm_num),benchmark hm (by norm_num),
    e,f,g,he,hf,hg,hef,heg,relax hfull ?_,d,d',h1,h2,h3,h4,relax hpart ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (n m)^2 by positivity)
    have h := pow_le_pow_left₀ hn.le (width hm hd) 5
    rw [mul_pow] at h
    linarith only [h,mul_le_mul_of_nonneg_right h5 (show 0 ≤ (radius m k:ℝ)^5 by positivity)]
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (n m)^3 by positivity)
    have h := pow_le_pow_left₀ hn.le (width hm hd) 6
    rw [mul_pow] at h
    linarith only [h,mul_le_mul_of_nonneg_right h6 (show 0 ≤ (radius m k:ℝ)^6 by positivity)]
#print axioms benchmark
#print axioms fraction_barrier
end Blind

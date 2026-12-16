import DCT
import Rates
import Coupling
import Pade
noncomputable section
namespace Blind
open Finset Grid

def ratio (m i : ℕ) : ℝ := rate (((i:ℝ)+1)/((m:ℝ)+1))

theorem bands (m : ℕ) : Bands m (dc m) (tmode m) (ratio m) := by
  have r (i : ℕ) (hi : i ∈ range m) :
      0 < ratio m i ∧ ratio m i < 1 ∧ ratio m i*(tmode m i)^2 = (1-ratio m i)^2 := by
    have h := rate_spec (show 0 < ((i:ℝ)+1)/((m:ℝ)+1) by positivity)
      (by apply (div_le_iff₀ (by positivity)).mpr
          linarith [show (i:ℝ)<m by exact_mod_cast (mem_range.mp hi)])
    refine ⟨h.1,h.2.1,?_⟩
    rw [tmode,theta,show Real.pi*((i:ℝ)+1)/((m:ℝ)+1) =
        Real.pi*(((i:ℝ)+1)/((m:ℝ)+1)) by ring]
    exact h.2.2.1
  exact {
    hr := fun i hi => (r i hi).1
    hu := fun i hi => (r i hi).2.1
    htr := fun i hi => (r i hi).2.2
    ht := fun i hi => (tmode_bound m i hi).1
    ht2 := fun i hi => (tmode_bound m i hi).2.1
    small := fun i hi => (tmode_bound m i hi).2.2
    hc := fun i _ y _ => Real.abs_cos_le_one _
    eigen := dct_eigen m
    complete := dct_complete m
    decay := fun _ hi => rate_decay (mem_range.mp hi)
    separated := fun D _ _ =>
      ⟨Real.exp (-(7*(D:ℝ)/(4*((m:ℝ)+1)))), (Real.exp_pos _).le,
        pade _ (by positivity),fun _ hi => rate_separated (mem_range.mp hi) D⟩
  }

/-- No unproved mode assumptions. All patterns supported on at most
    2k columns share one pair of hard locations in each fault model.
    The support may be anywhere, even in the interior. -/
theorem sparse_all_sizes {m k : ℕ} {L : Type*}
    (S : Finset ℕ) (hs : S.card ≤ 2*k) (hd : 0 < radius m k)
    (b : L → Node m → ℝ) (u : L → Grid.Field)
    (hu : ∀ j v, E m (u j) v = ∑ s, b j s * sample m v s)
    (hb : ∀ j, ∑ s, |b j s| ≤ 2)
    (hsupp : ∀ j s, b j s ≠ 0 → s.1.val ∈ S) :
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
      IndistinguishableBelow m u e f 1 1 (800/(radius m k:ℝ)^5) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
        IndistinguishableBelow m u e g d d' (610/(radius m k:ℝ)^6)) :=
  sparse_from_bands (bands m) S hs hd b u hu hb hsupp

#print axioms bands
#print axioms sparse_all_sizes
end Blind

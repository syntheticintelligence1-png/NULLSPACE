import Decode

/-!
# A universal precision obstruction for two scalar readouts

This is finite, with no regularity requirement on the unscaled
readout vectors. A dyadic shell of radius 2^j times the prescribed
separation can use only O(2^j) slots because each vector can be
scaled onto the same square by an independent admissible gain.
-/
noncomputable section
namespace Grid
open Finset
set_option maxHeartbeats 1000000

namespace Slot

private lemma shell {r η : ℝ} (q : ℕ) (h : 0 < η) (hr : η ≤ r)
    (hq : r ≤ (q:ℝ)*η) :
    ∃ j : ℕ, (2:ℝ)^j * η ≤ r ∧ r < 2 * (2:ℝ)^j * η := by
  induction q generalizing r with
  | zero => simp only [Nat.cast_zero,zero_mul] at hq; linarith
  | succ q ih =>
    push_cast at hq
    by_cases hl : r < 2 * η
    · exact ⟨0, by simpa, by simpa⟩
    obtain ⟨j, h1, h2⟩ := ih (r:=r/2) (by linarith) (by linarith)
    exact ⟨j+1, by rw [pow_succ]; linarith, by rw [pow_succ]; linarith⟩

private lemma split {w η : ℝ} (q : ℕ) (h : 0 < η) (hw : 0 ≤ w)
    (hq : w ≤ (q:ℝ)*η) :
    ∃ t : ℕ, t ≤ q ∧ (t:ℝ)*η ≤ w ∧ w < ((t:ℝ)+1)*η := by
  classical
  let P : ℕ → Prop := fun i => (i:ℝ)*η ≤ w
  let t := Nat.findGreatest P q
  have hle : t ≤ q := Nat.findGreatest_le _
  refine ⟨t, hle, Nat.findGreatest_spec (P:=P) (Nat.zero_le q) (by simpa [P]), ?_⟩
  rcases hle.eq_or_lt with he | ht
  · rw [he]
    linarith
  · have h0 : ¬ P (t+1) :=
      Nat.findGreatest_is_greatest (P:=P) (n:=q) (Nat.lt_succ_self t) ht
    unfold P at h0
    push_cast at h0
    exact lt_of_not_ge h0

def Inside (η R : ℝ) (t : ℕ) (z : ℝ) : Prop :=
  (t:ℝ) * η ≤ 4*R + z ∧ 4*R + z < ((t:ℝ)+1)*η

def InBox (η : ℝ) (s : ℕ × ℕ) (x y : ℝ) : Prop :=
  (s.2 = 0 ∧ |x| < η/2 ∧ |y| < η/2) ∨
  ∃ j : ℕ, 3*(2:ℝ)^j ≤ s.2 ∧ (s.2:ℝ) ≤ 5*(2:ℝ)^j ∧
    let R := (2:ℝ)^j * η
    ((s.1 = 0 ∧ x = R ∧ Inside η R s.2 y) ∨
     (s.1 = 1 ∧ -x = R ∧ Inside η R s.2 y) ∨
     (s.1 = 2 ∧ y = R ∧ Inside η R s.2 x) ∨
     (s.1 = 3 ∧ -y = R ∧ Inside η R s.2 x))

private lemma fit {r z η : ℝ} {q : ℕ} (h : 0 < η) (hr : η ≤ r)
    (hq : r ≤ (q:ℝ)*η) (hz : |z| ≤ r) :
    ∃ (c : ℝ) (t j : ℕ), 1/2 ≤ c ∧ c ≤ 1 ∧ t ≤ 5*q ∧
      3*(2:ℝ)^j ≤ t ∧ (t:ℝ) ≤ 5*(2:ℝ)^j ∧
      c*r = (2:ℝ)^j * η ∧ Inside η ((2:ℝ)^j * η) t (c*z) := by
  obtain ⟨j,h1,h2⟩ := shell q h hr hq
  let R := (2:ℝ)^j * η
  have hr0 := h.trans_le hr
  have ha : 0 < R := by unfold R; positivity
  let c := R/r
  have hc : 1/2 ≤ c := by
    unfold c R
    rw [le_div_iff₀ hr0]
    linarith
  have hc' : c ≤ 1 := by
    unfold c R
    rw [div_le_iff₀ hr0]
    linarith
  have he : c*r = R := div_mul_cancel₀ _ hr0.ne'
  have hb : |c*z| ≤ R := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)]
    exact (mul_le_mul_of_nonneg_left hz (by linarith)).trans_eq he
  have hb' := abs_le.mp hb
  change R ≤ r at h1
  obtain ⟨t, ht, hl, hu⟩ := split (w:=4*R+c*z) (5*q) h
    (by linarith) (by push_cast; linarith)
  refine ⟨c,t,j,hc,hc',ht,?_,?_,he,hl,hu⟩
  · have hbnd : (3 * 2^j : ℕ) < t+1 := by
      apply (Nat.cast_lt (α:=ℝ)).mp
      push_cast
      apply lt_of_mul_lt_mul_right _ h.le
      unfold R at *
      linarith only [hu,hb']
    exact_mod_cast (Nat.le_of_lt_succ hbnd)
  · apply le_of_mul_le_mul_right _ h
    unfold R at *
    linarith only [hl,hb']

lemma locate {η x y : ℝ} {q : ℕ} (h : 0 < η)
    (hx : |x| ≤ (q:ℝ)*η) (hy : |y| ≤ (q:ℝ)*η) :
    ∃ (s : ℕ × ℕ) (c : ℝ), s ∈ range 4 ×ˢ range (5*q+1) ∧
      1/2 ≤ c ∧ c ≤ 1 ∧ InBox η s (c*x) (c*y) := by
  by_cases h0 : max |x| |y| < η
  · rw [max_lt_iff] at h0
    refine ⟨(0,0), 1/2, by simp, le_rfl, by norm_num, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
      rw [abs_mul, abs_of_pos (show (0:ℝ)<1/2 by norm_num)] <;> linarith
  rcases le_total |y| |x| with a | a
  · rw [max_eq_left a] at h0
    obtain ⟨c,t,j,hc,hc',ht,hl,hu,he,hi⟩ := fit h (not_lt.mp h0) hx a
    rcases le_total 0 x with hsgn | hsgn
    · rw [abs_of_nonneg hsgn] at he
      exact ⟨(0,t), c, by simp [Nat.lt_succ_of_le ht], hc,hc',
        .inr ⟨j,hl,hu,.inl ⟨rfl,he,hi⟩⟩⟩
    · rw [abs_of_nonpos hsgn,mul_neg] at he
      exact ⟨(1,t), c, by simp [Nat.lt_succ_of_le ht], hc,hc',
        .inr ⟨j,hl,hu,.inr (.inl ⟨rfl,he,hi⟩)⟩⟩
  · rw [max_eq_right a] at h0
    obtain ⟨c,t,j,hc,hc',ht,hl,hu,he,hi⟩ := fit h (not_lt.mp h0) hy a
    rcases le_total 0 y with hsgn | hsgn
    · rw [abs_of_nonneg hsgn] at he
      exact ⟨(2,t), c, by simp [Nat.lt_succ_of_le ht], hc,hc',
        .inr ⟨j,hl,hu,.inr (.inr (.inl ⟨rfl,he,hi⟩))⟩⟩
    · rw [abs_of_nonpos hsgn,mul_neg] at he
      exact ⟨(3,t), c, by simp [Nat.lt_succ_of_le ht], hc,hc',
        .inr ⟨j,hl,hu,.inr (.inr (.inr ⟨rfl,he,hi⟩))⟩⟩

lemma close {η x y x' y' : ℝ} {s : ℕ × ℕ} (h : 0 < η)
    (h1 : InBox η s x y) (h2 : InBox η s x' y') :
    |x-x'| < η ∧ |y-y'| < η := by
  rcases h1 with ⟨hs,hx,hy⟩ | ⟨j,ha,hb,hj⟩ <;>
    rcases h2 with ⟨hs',hx',hy'⟩ | ⟨k,ha',hb',hk⟩
  · have ax := abs_lt.mp hx
    have ax' := abs_lt.mp hx'
    have ay := abs_lt.mp hy
    have ay' := abs_lt.mp hy'
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · rw [hs,Nat.cast_zero] at ha'
    linarith [show (0:ℝ)<2^k by positivity]
  · rw [hs',Nat.cast_zero] at ha
    linarith [show (0:ℝ)<2^j by positivity]
  have he : j=k := by
    rcases lt_trichotomy j k with hlt | he | hgt
    · have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show j+1≤k by omega)
      rw [pow_succ] at hh
      linarith [show (0:ℝ)<2^j by positivity]
    · exact he
    · have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show k+1≤j by omega)
      rw [pow_succ] at hh
      linarith [show (0:ℝ)<2^k by positivity]
  subst k
  dsimp only [Inside] at hj hk
  rcases hj with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases hk with ⟨a',b',c'⟩|⟨a',b',c'⟩|⟨a',b',c'⟩|⟨a',b',c'⟩ <;>
    try omega
  all_goals constructor <;> rw [abs_lt] <;> constructor <;> linarith only [h,b,c,b',c']

end Slot

/-- Every gain in [1/2,1] has a physically admissible loss in [1/10,1]. -/
theorem realizeGain {r c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : 1/2 ≤ c) (h' : c ≤ 1) :
    ∃ d : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ d/(1-d*r)=c := by
  have hc : 0 ≤ c := by linarith
  have ht : 0 < 1+c*r := by positivity
  have ht' : 1+c*r ≤ 2 := by nlinarith
  refine ⟨c/(1+c*r), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ ht]
    linarith
  · rw [div_le_iff₀ ht]
    nlinarith
  · rw [show 1-c/(1+c*r)*r = 1/(1+c*r) by field_simp]
    field_simp

/-- With uncertain severity, any N ≥ 25 locations with both unit-gain
coordinates bounded by R have max-norm separation at most 20R/(N-24).
The voltage fields may differ between the two readouts. -/
theorem packingUpper {ι : Type*} [Fintype ι] (x y r : ι → ℝ) {R η : ℝ}
    (hN : 25 ≤ Fintype.card ι) (h : 0 < η)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hb : ∀ i, |x i| ≤ R ∧ |y i| ≤ R)
    (hsep : ∀ i j, i ≠ j → ∀ d d' : ℝ,
      1/10 ≤ d → d ≤ 1 → 1/10 ≤ d' → d' ≤ 1 →
      η ≤ max |d/(1-d*r i)*x i - d'/(1-d'*r j)*x j|
              |d/(1-d*r i)*y i - d'/(1-d'*r j)*y j|) :
    ((Fintype.card ι : ℝ)-24)*η ≤ 20*R := by
  classical
  let q := (Fintype.card ι - 5)/20
  have hlow : Fintype.card ι ≤ 20*q + 24 := by unfold q; omega
  have hhigh : 4*(5*q+1) < Fintype.card ι := by unfold q; omega
  by_contra! bad
  have hv : (Fintype.card ι : ℝ) ≤ 20*(q:ℝ) + 24 := by exact_mod_cast hlow
  have hq : R ≤ (q:ℝ) * η := by
    linarith only [bad,mul_le_mul_of_nonneg_right hv h.le]
  choose s c hs using fun i =>
    Slot.locate h ((hb i).1.trans hq) ((hb i).2.trans hq)
  have hbound : (@univ ι _).card ≤ (range 4 ×ˢ range (5*q+1)).card := by
    apply card_le_card_of_injOn s (fun i _ => (hs i).1)
    intro i _ j _ he
    by_contra hne
    obtain ⟨d,hd,hd',heq⟩ :=
      realizeGain (hr i).1 (hr i).2 (hs i).2.1 (hs i).2.2.1
    obtain ⟨u,hu,hu',heq'⟩ :=
      realizeGain (hr j).1 (hr j).2 (hs j).2.1 (hs j).2.2.1
    have h0 := hsep i j hne d u hd hd' hu hu'
    rw [heq,heq'] at h0
    have hi := (hs i).2.2.2
    rw [he] at hi
    exact (not_lt.mpr h0) (max_lt_iff.mpr (Slot.close h hi (hs j).2.2.2))
  rw [card_univ, card_product, card_range, card_range] at hbound
  exact (not_lt.mpr hbound) hhigh

#print axioms realizeGain
#print axioms packingUpper
end Grid

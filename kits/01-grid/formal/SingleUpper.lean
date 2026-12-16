import CenterPhysical
import Decode
import Bridge

/-!
Converse to signed single-scalar coding. The proof counts both signs
of the raw coefficients and realizes adversarial gains at two sites.
The exponential obstruction holds for every pair of fixed unit-budget
boundary functionals on a square grid.
-/
noncomputable section
namespace Grid.Single
open Grid Grid.Edge Finset
set_option maxHeartbeats 1800000
variable {m : ℕ}

private theorem extreme {ι : Type*} [DecidableEq ι] (x : ι → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → ∀ a b : ℝ, 1/2 ≤ a → a ≤ 1 → 1/2 ≤ b → b ≤ 1 →
      δ < |a*x i-b*x j|)
    (k : ℕ) (s : Finset ι) (hc : k+2 ≤ s.card) (hn : ∀ i ∈ s, 0 ≤ x i) :
    ∃ i ∈ s, 2^k*δ < x i := by
  induction k generalizing s with
  | zero =>
    obtain ⟨i,hi,hmax⟩ := exists_max_image s x (card_pos.mp (by omega))
    have hc' := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have h := hs i j hne.symm 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
    rw [one_mul,one_mul,abs_of_nonneg (sub_nonneg.mpr (hmax j hj'))] at h
    exact ⟨i,hi,by rw [pow_zero,one_mul]; linarith [hn j hj']⟩
  | succ k ih =>
    obtain ⟨i,hi,hmax⟩ := exists_max_image s x (card_pos.mp (by omega))
    have hc' := card_erase_of_mem hi
    obtain ⟨j,hj,hlo⟩ := ih (s.erase i) (by omega) (fun z hz => hn z (mem_of_mem_erase hz))
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have p : 0 < x i := (lt_trans (by positivity) hlo).trans_le (hmax j hj')
    have h2 : 2*x j < x i := by
      by_contra! h
      have hf := hs i j hne.symm (x j / x i) 1
        ((le_div_iff₀ p).mpr (by linarith)) ((div_le_iff₀ p).mpr (by linarith [hmax j hj']))
        (by norm_num) le_rfl
      rw [div_mul_cancel₀ _ p.ne',one_mul,sub_self,abs_zero] at hf
      linarith
    exact ⟨i,hi,by rw [pow_succ];linarith⟩

private theorem signed_packing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → ∀ a b : ℝ, 1/2 ≤ a → a ≤ 1 → 1/2 ≤ b → b ≤ 1 →
      δ < |a*x i-b*x j|)
    (k : ℕ) (hc : 2*(k+2) ≤ Fintype.card ι) : ∃ i, 2^k*δ < |x i| := by
  let s := univ.filter (fun i => 0 ≤ x i)
  let t := univ.filter (fun i => x i < 0)
  have hu : s ∪ t = univ := by
    ext i
    simp [s,t,le_or_gt]
  have hm := card_union_le s t
  rw [hu,card_univ] at hm
  by_cases h : k+2 ≤ s.card
  · obtain ⟨i,_,hi⟩ := extreme x hd hs k s h (fun i hi => (mem_filter.mp hi).2)
    exact ⟨i,hi.trans_le (le_abs_self _)⟩
  have hneg : ∀ i j, i ≠ j → ∀ a b : ℝ, 1/2 ≤ a → a ≤ 1 → 1/2 ≤ b → b ≤ 1 →
      δ < |a*(-x i)-b*(-x j)| := by
    intro i j hij a b ha ha1 hb hb1
    rw [show a*(-x i)-b*(-x j) = -(a*x i-b*x j) by ring,abs_neg]
    exact hs i j hij a b ha ha1 hb hb1
  obtain ⟨i,_,hi⟩ := extreme (fun i => -x i) hd hneg k t (by omega)
    (fun i hi => neg_nonneg.mpr (le_of_lt (mem_filter.mp hi).2))
  exact ⟨i,hi.trans_le (neg_le_abs _)⟩

private theorem raw_bound (hm : 0 < m) {e : Edge} (he : Good m e)
    {u : Field} (hu : Controlled m u 1) : |drop e u| ≤ 2*(m:ℝ) := by
  obtain ⟨p,hp,_⟩ := grid_dipole hm he (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  have hv (i j : ℕ) (h : Rim m i j) : |p i j - p 0 0| ≤ 2*(m:ℝ) :=
    Blind.dipole_diameter hm he hp (⟨i,Nat.lt_succ_of_le h.1⟩,⟨j,Nat.lt_succ_of_le h.2.1⟩)
  have h := hu (fun i j => p i j - p 0 0) (2*(m:ℝ)) (by positivity) hv
  have hs : E m u (fun i j => p i j - p 0 0) = E m u p := by
    simp only [E,line,sub_sub_sub_cancel_right]
  rwa [hs,symmE,hp,one_mul] at h

private theorem realize (hm : 0 < m) {e : Edge} (he : Good m e)
    (u v : Field) {g : ℝ} (hg : 1/2 ≤ g) (hg1 : g ≤ 1) :
    ∃ d w, 1/10 ≤ d ∧ d ≤ 1 ∧ Responds m e d u w ∧
      E m v w-E m v u = g*(drop e u*drop e v) := by
  obtain ⟨p,hp,hr,hr1,_⟩ := grid_dipole hm he (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  let d := g / (1 + g*drop e p)
  have hgp : 0 < g := by linarith
  have hden : 0 < 1 + g*drop e p := by positivity
  have hd : 1/10 ≤ d := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hd1 : d ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hne : 1 - d * drop e p ≠ 0 := by nlinarith
  have hval : d/(1-d*drop e p) = g := by
    rw [div_eq_iff hne]
    unfold d
    field_simp
  obtain ⟨w,hw⟩ := grid_repair hm he (show 0 ≤ d by linarith) hd1 u
  refine ⟨d,w,hd,hd1,hw,?_⟩
  rw [grid_readout hp hne hw,hval,mul_assoc]

/-- A fixed normalized scalar transfer has two locations with admissible
losses whose discrepancy is at most 4m²/2^((m+1)m−2). -/
theorem scalar_ceiling (hm : 0 < m) (u v : Field)
    (hu : Controlled m u 1) (hv : Controlled m v 1) :
    ∃ e f d d' w w', Good m e ∧ Good m f ∧ e ≠ f ∧
      1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
      Responds m e d u w ∧ Responds m f d' u w' ∧
      |E m v w-E m v w'| ≤ 4*(m:ℝ)^2/2^((m+1)*m-2) := by
  let k := (m+1)*m-2
  let δ := 4*(m:ℝ)^2/2^k
  let x (i : Wire m) := drop (edgeOf i) u * drop (edgeOf i) v
  have valid (i : Wire m) : Good m (edgeOf i) := by
    rcases i with ⟨j,i⟩|⟨i,j⟩
    · exact ⟨i.isLt,Nat.le_of_lt_succ j.isLt⟩
    · exact ⟨Nat.le_of_lt_succ i.isLt,j.isLt⟩
  have inj : Function.Injective (@edgeOf m) := by
    rintro (⟨j,i⟩|⟨i,j⟩) (⟨l,k⟩|⟨k,l⟩) h <;> simp [edgeOf,Fin.ext_iff] at * <;> tauto
  by_contra bad
  have hgap : ∀ i j, i ≠ j → ∀ a b : ℝ, 1/2 ≤ a → a ≤ 1 → 1/2 ≤ b → b ≤ 1 →
      δ < |a*x i-b*x j| := by
    intro i j hne a b ha ha1 hb hb1
    obtain ⟨d,w,hd,hd1,hw,h1⟩ := realize hm (valid i) u v ha ha1
    obtain ⟨d',w',hd',hd1',hw',h2⟩ := realize hm (valid j) u v hb hb1
    unfold x
    rw [←h1,←h2,sub_sub_sub_cancel_right]
    exact lt_of_not_ge (fun h => bad ⟨_,_,_,_,_,_,valid i,valid j,fun h => hne (inj h),
      hd,hd1,hd',hd1',hw,hw',h⟩)
  have hcard : 2*(k+2) ≤ Fintype.card (Wire m) := by
    simp only [Wire,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    unfold k
    have h2 : 2 ≤ (m+1)*m := by nlinarith
    omega
  obtain ⟨i,hi⟩ := signed_packing x (show 0 < δ by unfold δ; positivity) hgap k hcard
  have hh : |x i| ≤ (2*(m:ℝ))*(2*(m:ℝ)) := by
    rw [show x i = _ by rfl,abs_mul]
    exact mul_le_mul (raw_bound hm (valid i) hu) (raw_bound hm (valid i) hv) (abs_nonneg _)
      (by positivity)
  unfold δ at hi
  rw [mul_div_cancel₀ _ (by positivity)] at hi
  linarith

#print axioms scalar_ceiling
end Grid.Single

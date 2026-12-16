import Packing
import Block

/-!
# Sharp order of the two-transfer upper bound on the physical square

Each drive and pickup is normalized separately, in boundary ℓ¹ norm.
The two transfers can use different drives. Distinct faults are allowed
to have independent fractional conductance losses between 1/10 and 1.
-/
noncomputable section
namespace Grid
open Finset
set_option maxHeartbeats 1600000
variable {m D : ℕ}

def TransferClose (m : ℕ) (e f : Edge) (d d' z : ℝ) (u v : Field) :=
  (∃ w w' : Field, Responds m e d u w ∧ Responds m f d' u w') ∧
  (∀ w w' : Field, Responds m e d u w → Responds m f d' u w' →
     |E m v w - E m v w'| < z)

private lemma physical_close {e f : Edge} {p : Edge → Field} {d d' z : ℝ}
    (hm : 0 < m) (hp : Dipoles m p) (he : Good m e) (hf : Good m f)
    (hd : 1/10 ≤ d) (hd1 : d ≤ 1) (hd' : 1/10 ≤ d') (hd1' : d' ≤ 1)
    {u v : Field}
    (h : |d/(1-d*resistance p e)*(drop e u*drop e v) -
      d'/(1-d'*resistance p f)*(drop f u*drop f v)| < z) :
    TransferClose m e f d d' z u v := by
  obtain ⟨w,hw⟩ := grid_repair hm he (by linarith : 0 ≤ d) hd1 u
  obtain ⟨w',hw'⟩ := grid_repair hm hf (by linarith : 0 ≤ d') hd1' u
  refine ⟨⟨w,w',hw,hw'⟩, ?_⟩
  intro a b ha hb
  have haux {i : Edge} (hi : Good m i) {c : ℝ} (hc : 1/10 ≤ c) (hc' : c ≤ 1) :
      1-c*drop i (p i) ≠ 0 := by
    have hr := (all_resistances hm hp hi).2
    unfold resistance at hr
    nlinarith
  rw [show E m v a-E m v b=(E m v a-E m v u)-(E m v b-E m v u) by ring,
    grid_readout (hp _ he) (haux he hd hd1) ha,
    grid_readout (hp _ hf) (haux hf hd' hd1') hb, mul_assoc, mul_assoc _ (drop f u)]
  exact h

private def site (i : Fin D × Fin D) : Edge :=
  .Vt (D + i.1.val) (D + i.2.val)

private lemma site_distinct {i j : Fin D × Fin D} (h : i ≠ j) : site i ≠ site j := by
  intro h'
  simp only [site, Edge.Vt.injEq, Nat.add_left_cancel_iff] at h'
  exact h (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))

private lemma packing_budget (hm : 31 ≤ m) (h : D = (m+1)/4)
    (bad : ((Fintype.card (Fin D × Fin D):ℝ)-24) * (100000000 / ((m:ℝ)+1)^4)
       ≤ 20*(300/((m:ℝ)+1))^2) : False := by
  have hD : (8:ℝ) ≤ D := by exact_mod_cast (by omega : 8 ≤ D)
  have hn : (m:ℝ)+1 ≤ 5*D := by exact_mod_cast (by omega : m+1 ≤ 5*D)
  have hn2 := pow_le_pow_left₀ (by positivity) hn 2
  have hd2 := pow_le_pow_left₀ (by norm_num) hD 2
  rw [Fintype.card_prod, Fintype.card_fin] at bad
  push_cast at bad
  rw [div_pow, ←mul_div_assoc, ←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at bad
  have hsm : 100000000 * ((D:ℝ)^2-24) ≤ 20*300^2*((m:ℝ)+1)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < ((m:ℝ)+1)^2 by positivity)
    linarith only [bad]
  linarith only [hsm, hn2, hd2]

/-- Two arbitrary preselected drive-pickup pairs cannot separate all
    locations at scale 10⁸/n⁴, even with different drives and pickups.
    The locations and losses are the same for both one-shot measurements.
    The conclusion includes existence and applies to every solution. -/
theorem twoTransferCeiling (hm : 31 ≤ m) {u v u' v' : Field}
    (hu : Controlled m u 1) (hv : Controlled m v 1)
    (hu' : Controlled m u' 1) (hv' : Controlled m v' 1) :
    ∃ (e f : Edge) (d d' : ℝ), Good m e ∧ Good m f ∧ e ≠ f ∧
      1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
      TransferClose m e f d d' (100000000/((m:ℝ)+1)^4) u v ∧
      TransferClose m e f d d' (100000000/((m:ℝ)+1)^4) u' v' := by
  let D := (m+1)/4
  have hD : m+1 ≤ 8*D := by unfold D; omega
  have hn : 8 ≤ D := by unfold D; omega
  have hD' : 3*D ≤ m := by unfold D; omega
  have hm0 : 0 < m := by omega
  obtain ⟨p,hp⟩ := dipoles_exist hm0
  have he (i : Fin D × Fin D) : Good m (site i) := by
    simp only [Good, site]
    omega
  have hr (i : Fin D × Fin D) :
      0 ≤ resistance p (site i) ∧ resistance p (site i) ≤ 1 := by
    obtain ⟨h1,h2⟩ := all_resistances hm0 hp (he i)
    exact ⟨h1,by linarith⟩
  have hb (i : Fin D × Fin D) (w : Field) (hw : Controlled m w 1) :
      |drop (site i) w| ≤ 300 / ((m:ℝ)+1) := by
    unfold site
    exact Blind.block_bound (by omega) hD (by omega) (by omega) (by omega) (by omega) hw
  have hb' (i : Fin D × Fin D) (w z : Field) (hw : Controlled m w 1) (hz : Controlled m z 1) :
      |drop (site i) w * drop (site i) z| ≤ (300/((m:ℝ)+1))^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hb i w hw) (hb i z hz) (abs_nonneg _) (by positivity)
  have hN : 25 ≤ Fintype.card (Fin D × Fin D) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (show 25 ≤ 8*8 by decide).trans (Nat.mul_le_mul hn hn)
  by_contra bad
  apply packing_budget hm (show D = (m+1)/4 by rfl)
  apply packingUpper (fun i => drop (site i) u * drop (site i) v)
    (fun i => drop (site i) u' * drop (site i) v')
    (fun i => resistance p (site i)) hN (by positivity) hr
    (fun i => ⟨hb' i u v hu hv, hb' i u' v' hu' hv'⟩)
  intro i j hij d d' hd hd1 hd' hd1'
  apply le_of_not_gt
  intro small
  have hs := max_lt_iff.mp small
  exact bad ⟨site i,site j,d,d',he i,he j,site_distinct hij,hd,hd1,hd',hd1',
    physical_close hm0 hp (he i) (he j) hd hd1 hd' hd1' hs.1,
    physical_close hm0 hp (he i) (he j) hd hd1 hd' hd1' hs.2⟩

#print axioms twoTransferCeiling
end Grid

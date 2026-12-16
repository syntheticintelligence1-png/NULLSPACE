import CenterPhysical
import PackedPhysical
import Pairs

/-!
One pair of locations simultaneously bounds every normalized signed
transfer. Polarization converts ordinary rim data to bilinear readouts.
-/
noncomputable section
namespace Grid
set_option maxHeartbeats 1800000
variable {m : ℕ}

theorem transferCeiling (hm : 0 < m) :
    ∃ e f : Edge, Good m e ∧ Good m f ∧ e ≠ f ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ u v : Field, Controlled m u 1 → Controlled m v 1 →
      TransferClose m e f d d (d*(200000000/(n m)^3)) u v := by
  obtain ⟨e,f,he,hf,hne,hpair⟩ := Blind.center_all_pairs_scaled hm
  refine ⟨e,f,he,hf,hne,?_⟩
  intro d hd hd1 u v hu hv
  obtain ⟨p,hp,_,_,pa,_⟩ := grid_dipole hm he hd.le hd1
  obtain ⟨q,hq,_,_,qa,_⟩ := grid_dipole hm hf hd.le hd1
  let a := d/(1-d*drop e p)
  let b := d/(1-d*drop f q)
  let z := d*(200000000/(n m)^3)
  have hn := npos m
  have hz : 0 < z := by unfold z; positivity
  have h : ∀ i j x y, Rim m i j → Rim m x y → |D a p i j x y - D b q i j x y| ≤ z := by
    intro i j x y hij hxy
    let s : Node m := (⟨i,Nat.lt_succ_of_le hij.1⟩,⟨j,Nat.lt_succ_of_le hij.2.1⟩)
    let t : Node m := (⟨x,Nat.lt_succ_of_le hxy.1⟩,⟨y,Nat.lt_succ_of_le hxy.2.1⟩)
    obtain ⟨⟨w,w',hw,hw'⟩,hvol⟩ := hpair d hd.le hd1 d hd le_rfl s t hij hxy
    obtain ⟨l,hl⟩ := exists_pair s t
    have h1 : Responds m e d l w := fun k => (hw k).trans (hl k).symm
    have h2 : Responds m f d l w' := fun k => (hw' k).trans (hl k).symm
    have ep : drop e l = volt s t p := by rw [← hp,symmE,hl]
    have eq : drop f l = volt s t q := by rw [← hq,symmE,hl]
    have h3 := hvol w w' hw hw'
    rw [← hl,← hl,show E m l w-E m l w'=(E m l w-E m l l)-(E m l w'-E m l l) by ring,
      grid_readout hp (by linarith) h1,grid_readout hq (by linarith) h2,
      ep,eq,mul_assoc,mul_assoc _ (volt s t q),←sq,←sq] at h3
    exact h3.le
  have h4 := contractBound hu hv (by norm_num) hz.le h
  rw [polar hp,polar hq,one_mul,one_mul] at h4
  obtain ⟨w,hw⟩ := grid_repair hm he hd.le hd1 u
  obtain ⟨w',hw'⟩ := grid_repair hm hf hd.le hd1 u
  refine ⟨⟨w,w',hw,hw'⟩,?_⟩
  intro current current' hc hc'
  rw [show E m v current-E m v current' =
    (E m v current-E m v u)-(E m v current'-E m v u) by ring,
    grid_readout hp (by linarith) hc,grid_readout hq (by linarith) hc']
  change |a*drop e u*drop e v-b*drop f u*drop f v| < z
  rw [abs_le] at h4
  rw [abs_lt]
  constructor <;> linarith

#print axioms transferCeiling
end Grid

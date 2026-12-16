import Powers

/-!
Any single scalar power readout fails when the conductance loss may
range from 1/10 to 1. Four incident edge drops at an interior node
sum to zero with signs. Two magnitudes are within a factor three.
Adjusting the two hypothetical losses makes the powers equal.
-/
noncomputable section
namespace Grid.Power
open Grid Grid.Edge Finset
variable {m : ℕ}
set_option maxHeartbeats 2200000

private def spike (i j : ℕ) : ℝ := if i = 1 ∧ j = 1 then 1 else 0

private theorem line_spike (hm : 2 ≤ m) (u : ℕ → ℝ) :
    line m u (fun k => if k = 1 then 1 else 0) =
      (u 1-u 0) - (u 2-u 1) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, m=q+1+1 := ⟨m-2,by omega⟩
  rw [line,sum_range_succ',sum_range_succ']
  simp
  ring

private def arm (i : Fin 4) : Edge :=
  if i.val=0 then H 0 1 else if i.val=1 then H 1 1 else
  if i.val=2 then Vt 1 0 else Vt 1 1

private theorem arm_good (hm : 2 ≤ m) (i : Fin 4) : Good m (arm i) := by
  unfold arm
  split_ifs <;> simp only [Good] <;> omega

private theorem arm_inj : Function.Injective arm := by
  intro i j hij
  unfold arm at hij
  apply Fin.ext
  split_ifs at hij <;> first | contradiction | omega

private def localDrop (u : Field) (i : Fin 4) : ℝ :=
  if i.val = 0 ∨ i.val = 2 then drop (arm i) u else -drop (arm i) u

private theorem localAbs (u : Field) (i : Fin 4) : |localDrop u i| = |drop (arm i) u| := by
  unfold localDrop
  split <;> simp

private theorem balance (hm : 2 ≤ m) {u : Field} (hu : Controlled m u 1) :
    ∑ i : Fin 4, localDrop u i = 0 := by
  have zero : E m u spike = 0 := by
    have h := hu spike 0 le_rfl (by
      intro x y hxy
      unfold Rim at hxy
      simp [spike,show ¬(x=1 ∧ y=1) by omega])
    simpa using h
  have hs : E m u spike =
      ((u 1 1-u 0 1) - (u 2 1-u 1 1)) + ((u 1 1-u 1 0) - (u 1 2-u 1 1)) := by
    unfold E
    congr 1
    · rw [sum_eq_single 1]
      · simpa [spike] using line_spike hm (fun i => u i 1)
      · intro j _ hj; simp [spike,hj,line]
      · intro h; exact False.elim (h (by simp; omega))
    · rw [sum_eq_single 1]
      · rw [show spike 1 = fun k => if k = 1 then 1 else 0 by funext k; simp [spike]]; simpa using line_spike hm (u 1)
      · intro j _ hj; simp [spike,hj,line]
      · intro h; exact False.elim (h (by simp; omega))
  rw [hs] at zero
  norm_num [Fin.sum_univ_succ,localDrop,arm,drop]
  linarith

private theorem close_pair (x : Fin 4 → ℝ) (h : ∑ i, x i = 0) :
    ∃ i j, i ≠ j ∧ |x j| ≤ |x i| ∧ |x i| ≤ 3*|x j| := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
  have hc : (univ.erase i).card = 3 := by simp [card_erase_of_mem hi]
  have hz : ∑ j ∈ univ.erase i, x j = - x i := by
    have hh := sum_erase_add univ x hi
    linarith
  have hl : |x i| ≤ ∑ j ∈ univ.erase i, |x j| := by
    simpa [hz] using abs_sum_le_sum_abs x (univ.erase i)
  by_contra bad
  have hsum : ∑ j ∈ univ.erase i, 3*|x j| < ∑ _j ∈ univ.erase i, |x i| := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
    intro j hj
    exact lt_of_not_ge (fun hle => bad ⟨i,j,(mem_erase.mp hj).1.symm,hmax j (mem_univ _),hle⟩)
  rw [← mul_sum,sum_const,hc,nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

private theorem realizeGain (hm : 0 < m) {e : Edge} (he : Good m e)
    (u : Field) {g : ℝ} (hg : 1/9 ≤ g) (hg1 : g ≤ 1) :
    ∃ d w, 1/10 ≤ d ∧ d ≤ 1 ∧ Responds m e d u w ∧
      delta m u w = g*(drop e u)^2 := by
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
  rw [delta,grid_readout hp hne hw,hval]
  ring

theorem onePowerImpossible (hm : 2 ≤ m) (u : Field) (hu : Controlled m u 1) :
    ∃ e f d d' w w', Good m e ∧ Good m f ∧ e ≠ f ∧
      1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
      Responds m e d u w ∧ Responds m f d' u w' ∧ delta m u w = delta m u w' := by
  obtain ⟨i,j,hij,h1,h2⟩ := close_pair _ (balance hm hu)
  rw [localAbs,localAbs] at h1 h2
  have hz : (drop (arm j) u)^2 ≤ (drop (arm i) u)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hz' : (drop (arm i) u)^2 ≤ 9*(drop (arm j) u)^2 := by
    simpa [mul_pow,show (3:ℝ)^2 = 9 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h2 2
  obtain ⟨g,hg,hg',hval⟩ : ∃ g : ℝ, 1/9 ≤ g ∧ g ≤ 1 ∧
      (1/9)*(drop (arm i) u)^2 = g*(drop (arm j) u)^2 := by
    by_cases h : (drop (arm j) u)^2 = 0
    · exact ⟨1/9,le_rfl,by norm_num,by linarith⟩
    have hp := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)
    exact ⟨(1/9)*(drop (arm i) u)^2 / (drop (arm j) u)^2,
      (le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith),
      (div_mul_cancel₀ _ h).symm⟩
  obtain ⟨d,w,hd,hd1,hw,hp⟩ := realizeGain (by omega) (arm_good hm i) u le_rfl (by norm_num)
  obtain ⟨d',w',hd',hd1',hw',hp'⟩ := realizeGain (by omega) (arm_good hm j) u hg hg'
  exact ⟨_,_,_,_,_,_,arm_good hm i,arm_good hm j,fun h => hij (arm_inj h),
    hd,hd1,hd',hd1',hw,hw',hp.trans (hval.trans hp'.symm)⟩

#print axioms onePowerImpossible
end Grid.Power

import Two
import PackedPhysical
import Pairs

/-!
# Sharp two-transfer separation including dependence on the loss floor

Every drive and every pickup is allowed a unit boundary ℓ¹ budget.
The lower design uses identical drives. The upper bound allows both
drives to vary and loads and pickups to be signed independently.
-/
noncomputable section
namespace Grid
set_option maxHeartbeats 1800000
variable {m : ℕ}

/-- Existence and separation of the actual measured transfer voltages,
with no voltage reference chosen. -/
def TwoGuarantee (m : ℕ) (a z : ℝ) : Prop :=
  ∃ u v u' v' : Field, Controlled m u 1 ∧ Controlled m v 1 ∧
    Controlled m u' 1 ∧ Controlled m v' 1 ∧
    ∀ (e f : Edge) (d d' : ℝ), Good m e → Good m f → e ≠ f →
      a ≤ d → d ≤ 1 → a ≤ d' → d' ≤ 1 →
      (∃ w w' q q' : Field, Responds m e d u w ∧ Responds m f d' u w' ∧
        Responds m e d u' q ∧ Responds m f d' u' q') ∧
      (∀ w w' q q' : Field, Responds m e d u w → Responds m f d' u w' →
        Responds m e d u' q → Responds m f d' u' q' →
        z ≤ max |E m v w - E m v w'| |E m v' q - E m v' q'|)

private def times (c : ℝ) (u : Field) : Field := fun i j => c*u i j

private lemma right_times (m : ℕ) (u v : Field) (c : ℝ) :
    E m u (times c v) = c * E m u v := by
  simpa [times] using affineE m u v v c 0 0

private lemma left_times (m : ℕ) (u v : Field) (c : ℝ) :
    E m (times c u) v = c * E m u v := by
  rw [symmE, right_times, symmE]

private lemma unit_budget {u : Field} {c : ℝ} (hu : Controlled m u c)
    (hc : 0 < c) : Controlled m (times (1/c) u) 1 := by
  intro v z hz hv
  rw [left_times, abs_mul, abs_of_pos (by positivity : 0 < 1/c), one_mul]
  apply (mul_le_mul_of_nonneg_left (hu v z hz hv)
    (by positivity : 0 ≤ 1/c)).trans
  exact le_of_eq (by field_simp)

private lemma restore {e : Edge} {d : ℝ} {w : Field}
    (h : Responds m e d (times (1/(4*n m)) U) w) :
    Responds m e d U (times (4*n m) w) := by
  have hn := npos m
  have hd : drop e (times (4*n m) w) = 4*n m*drop e w := by
    cases e <;> simp only [drop,times,mul_sub]
  intro v
  have ht := h v
  rw [left_times] at ht
  rw [left_times, hd, show E m U v =
    4*n m*(1/(4*n m)*E m U v) by field_simp]
  linear_combination (4*n m) * ht

private lemma output_normalized (v w w' : Field) {k : ℝ} (hk : 0 < k) :
    observation m (times (4*n m) w) v k - observation m (times (4*n m) w') v k =
    E m (times (1/k) v) w - E m (times (1/k) v) w' := by
  have hn := npos m
  rw [observation,observation,right_times,right_times,left_times,left_times]
  field_simp
  ring

private lemma outcome_unique {e : Edge} {u w w' : Field} {d : ℝ}
    (hm : 0 < m) (he : Good m e) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hw : Responds m e d u w) (hw' : Responds m e d u w') (v : Field) :
    E m v w = E m v w' := by
  obtain ⟨p,hp,_,_,ha,_⟩ := grid_dipole hm he hd hd1
  have h : 1-d*drop e p ≠ 0 := by linarith
  linarith only [grid_readout hp h hw v, grid_readout hp h hw' v]

theorem twoGuaranteeLower (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    TwoGuarantee m a (a/(256*(n m)^4)) := by
  have hn := npos m
  let u := times (1/(4*n m)) U
  let v := times (1/(16*(n m)^3)) (Pack m)
  have hu : Controlled m u 1 := unit_budget (controlU m) (by positivity)
  have hv : Controlled m v 1 := unit_budget (controlPack m) (by positivity)
  refine ⟨u,u,u,v,hu,hu,hu,hv,?_⟩
  intro e f d d' he hf hne hd hd1 hd' hd1'
  obtain ⟨w,hw⟩ := grid_repair hm he (ha.le.trans hd) hd1 u
  obtain ⟨w',hw'⟩ := grid_repair hm hf (ha.le.trans hd') hd1' u
  refine ⟨⟨w,w',w,w',hw,hw',hw,hw'⟩,?_⟩
  intro s t q q' hs ht hq hq'
  rw [outcome_unique hm he (ha.le.trans hd) hd1 hq hs,
      outcome_unique hm hf (ha.le.trans hd') hd1' hq' ht]
  apply le_of_not_gt
  intro small
  obtain ⟨h0,h1⟩ := max_lt_iff.mp small
  apply hne
  apply (twoStable hm he hf (ha.le.trans hd) hd1 (ha.le.trans hd') hd1' hd'
    (restore hs) (restore ht) ?_ ?_).1
  · unfold Y0
    rw [output_normalized _ _ _ (by positivity)]
    exact h0
  · unfold Y1
    rw [output_normalized _ _ _ (by positivity)]
    exact h1

/-- Scale the gain by c, where 0 < c ≤ 1, using a single new loss
independent of the chosen drive and pickup. -/
private lemma scale_loss {r c d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3/4)
    (hd : 1/10 ≤ d) (hd' : d ≤ 1) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ b : ℝ, c/10 ≤ b ∧ b ≤ 1 ∧ b/(1-b*r) = c*(d/(1-d*r)) := by
  have h0 : 0 ≤ d := by linarith
  have hh : 0 ≤ d*r := by positivity
  have h1 : 0 < 1-d*r := by nlinarith
  let k := 1-d*r+c*(d*r)
  have hk : 0 < k := by unfold k; positivity
  have hu : k ≤ 1 := by unfold k; nlinarith
  refine ⟨c*d/k, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hk]
    calc
      c/10*k ≤ c/10 := mul_le_of_le_one_right (by positivity) hu
      _ = c*(1/10) := by ring
      _ ≤ c*d := mul_le_mul_of_nonneg_left hd hc.le
  · rw [div_le_iff₀ hk]
    have h : 0 ≤ (1-c)*(1-d*r) := mul_nonneg (by linarith) h1.le
    unfold k
    nlinarith
  · rw [show 1-(c*d/k)*r = (1-d*r)/k by
          field_simp; unfold k; ring]
    field_simp

private lemma rescale_obstruction {e f : Edge} {d d' c : ℝ}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 1/10 ≤ d) (hd1 : d ≤ 1) (hd' : 1/10 ≤ d') (hd1' : d' ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ b b' : ℝ, c/10 ≤ b ∧ b ≤ 1 ∧ c/10 ≤ b' ∧ b' ≤ 1 ∧
     ∀ u v z, TransferClose m e f d d' z u v →
       TransferClose m e f b b' (c*z) u v := by
  obtain ⟨p,hp,hr,hr1,_⟩ := grid_dipole hm he (d:=1) (by norm_num) le_rfl
  obtain ⟨q,hq,hr',hr1',_⟩ := grid_dipole hm hf (d:=1) (by norm_num) le_rfl
  obtain ⟨b,hb,hb1,heg⟩ := scale_loss hr hr1 hd hd1 hc hc1
  obtain ⟨b',hb',hb1',hfg⟩ := scale_loss hr' hr1' hd' hd1' hc hc1
  have hb0 : 0 ≤ b := by linarith
  have hb0' : 0 ≤ b' := by linarith
  refine ⟨b,b',hb,hb1,hb',hb1',?_⟩
  intro u v z original
  obtain ⟨w,hw⟩ := grid_repair hm he hb0 hb1 u
  obtain ⟨w',hw'⟩ := grid_repair hm hf hb0' hb1' u
  refine ⟨⟨w,w',hw,hw'⟩,?_⟩
  obtain ⟨⟨s,t,hs,ht⟩,hsep⟩ := original
  intro x y hx hy
  have hne (a r : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : r ≤ 3/4) :
      1-a*r ≠ 0 := by nlinarith
  have h0 := hsep s t hs ht
  rw [show E m v s - E m v t = (E m v s-E m v u)-(E m v t-E m v u) by ring,
    grid_readout hp (hne _ _ (by linarith) hd1 hr1) hs,
    grid_readout hq (hne _ _ (by linarith) hd1' hr1') ht] at h0
  rw [show E m v x - E m v y = (E m v x-E m v u)-(E m v y-E m v u) by ring,
    grid_readout hp (hne _ _ hb0 hb1 hr1) hx,
    grid_readout hq (hne _ _ hb0' hb1' hr1') hy, heg, hfg]
  convert mul_lt_mul_of_pos_left h0 hc using 1
  rw [←abs_of_pos hc] -- put the positive prefactor under the absolute value
  simp only [← abs_mul]
  congr 1
  rw [abs_of_pos hc]
  ring

/-- Both directions under exactly the same normalization, for all n≥32
and every positive floor at most 10 percent. -/
theorem twoTransferOrder (hm : 31 ≤ m) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/10) :
    TwoGuarantee m a (a/(256*(n m)^4)) ∧
    ¬ TwoGuarantee m a (1000000000*a/(n m)^4) := by
  refine ⟨twoGuaranteeLower (by omega) ha,?_⟩
  rintro ⟨u,v,u',v',hu,hv,hu',hv',sep⟩
  obtain ⟨e,f,d,d',he,hf,hne,hd,hd1,hd',hd1',x,y⟩ :=
    twoTransferCeiling hm hu hv hu' hv'
  obtain ⟨b,b',hb,hb1,hb',hb1',hz⟩ := rescale_obstruction (by omega : 0<m)
    he hf hd hd1 hd' hd1' (by positivity : 0<10*a) (by linarith)
  rw [show 10*a/10=a by ring] at hb hb'
  have h0 := hz _ _ _ x
  have h1 := hz _ _ _ y
  obtain ⟨⟨s,t,q,q',hs,ht,hq,hq'⟩,h⟩ := sep e f b b' he hf hne hb hb1 hb' hb1'
  have h2 := h s t q q' hs ht hq hq'
  rw [show 1000000000*a/(n m)^4 = 10*a*(100000000/((m:ℝ)+1)^4) by unfold n; ring] at h2
  exact (not_lt.mpr h2) (max_lt_iff.mpr ⟨h0.2 s t hs ht,h1.2 q q' hq hq'⟩)

#print axioms twoGuaranteeLower
#print axioms twoTransferOrder
end Grid

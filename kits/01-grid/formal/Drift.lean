import Pairs

/-!
# Drift rejection with three raw readings

The intact conductance is a single unknown positive multiplier.
The voltage offsets need only be symmetric on opposite boundary
traces as specified below. No intact reading enters the decoder.
-/
namespace Grid.Offset
open Grid Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {m : ℕ}

def P : Field := fun x y => (x:ℝ)-y
def Q (m : ℕ) : Field := fun x y => 2*W x y - m*U x y
def digit (m : ℕ) (e : Edge) : ℤ := 2*B e - m

/-- A trace symmetric under swapping coordinates, whose differences
across opposite sides are symmetric under reversal. -/
def Reject (m : ℕ) (o : Field) : Prop :=
  ∀ i ≤ m, o m i = o i m ∧ o 0 i = o i 0 ∧
    o m (m-i)-o 0 (m-i) = o m i-o 0 i

lemma Pformula (m : ℕ) (v : Field) :
    E m P v = ∑ i ∈ range (m+1), (v m i-v 0 i-(v i m-v i 0)) := by
  rw [E, sum_sub_distrib, sub_eq_add_neg]
  congr 1
  · apply sum_congr rfl
    intro i _
    have h (k : ℕ) : P (k+1) i - P k i = 1 := by simp [P]
    simp only [line,h,one_mul]
    exact sum_range_sub (fun j => v j i) m
  · rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have h (k : ℕ) : P i (k+1) - P i k = -1 := by simp [P]
    simp only [line,h,neg_one_mul,sum_neg_distrib,sum_range_sub]

lemma Qformula (m : ℕ) (v : Field) :
    E m (Q m) v = ∑ i ∈ range (m+1),
      (2*(i:ℝ)-m)*(v m i-v 0 i + (v i m-v i 0)) := by
  rw [symmE, show Q m = fun i j => 2*W i j + (-(m:ℝ))*U i j + 0 by
      funext i j; unfold Q; ring, affineE,symmE m v W,symmE m v U,drive,pickupW]
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem budgets (m : ℕ) :
    Controlled m P (4*n m) ∧ Controlled m V (4*(n m)^2) ∧
    Controlled m (Q m) (4*(n m)^2) := by
  refine ⟨?_,controlV m,?_⟩
  · intro v z _ hv
    rw [Pformula,show 4*n m*z = n m*(4*z) by ring]
    apply sumBound
    intro i hi
    have a := abs_le.mp (hv m i (by unfold Rim; omega))
    have b := abs_le.mp (hv 0 i (by unfold Rim; omega))
    have c := abs_le.mp (hv i m (by unfold Rim; omega))
    have d := abs_le.mp (hv i 0 (by unfold Rim; omega))
    exact abs_le.mpr (by constructor <;> linarith)
  · intro v z _ hv
    rw [Qformula, show 4*(n m)^2*z = n m*(n m*(4*z)) by ring]
    apply sumBound
    intro i hi
    have h : |2*(i:ℝ)-m| ≤ n m := by
      unfold n
      have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
      exact abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i])
    rw [abs_mul]
    exact mul_le_mul h (sideBound hi hv) (abs_nonneg _) (npos m).le

theorem cancel {o : Field} (h : Reject m o) :
    E m P o = 0 ∧ E m V o = 0 ∧ E m (Q m) o = 0 := by
  rw [Pformula,pickupV,Qformula]
  refine ⟨?_,?_,?_⟩
  · apply sum_eq_zero
    intro i hi
    obtain ⟨h1,h2,_⟩ := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [h1,h2,sub_self]
  · apply sum_eq_zero
    intro i hi
    obtain ⟨h1,h2,_⟩ := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [h1,h2]
    ring
  · let f (i : ℕ) := (2*(i:ℝ)-m)*(o m i-o 0 i+(o i m-o i 0))
    have he : (∑ i ∈ range (m+1), f i) = -(∑ i ∈ range (m+1), f i) := by
      rw [←sum_neg_distrib, ←sum_range_reflect f (m+1)]
      apply sum_congr rfl
      intro i hi
      have hle : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
      obtain ⟨h1,h2,h3⟩ := h i hle
      obtain ⟨h4,h5,_⟩ := h (m-i) (by omega)
      unfold f
      rw [Nat.add_sub_cancel, Nat.cast_sub hle, ←h1, ←h2, ←h4, ←h5, h3]
      ring
    change (∑ i ∈ range (m+1), f i) = 0
    linarith only [he]

lemma cancelU (m : ℕ) : Reject m U := by
  intro i hi
  simp only [U,Nat.cast_sub hi]
  exact ⟨by ring,by ring,by ring⟩

lemma pabs (e : Edge) : |drop e P| = 1 := by
  cases e <;> simp [P,drop]

lemma qdrop (m : ℕ) (e : Edge) : drop e (Q m) = (digit m e:ℝ) := by
  have h : drop e (Q m) = 2*drop e W - m*drop e U := by
    cases e <;> unfold drop Q <;> ring
  rw [h,dW,dU,digit]
  push_cast
  ring

lemma digitBound {e : Edge} (he : Good m e) : |(digit m e:ℝ)| ≤ 2*n m := by
  have h : 0 ≤ (B e:ℝ) ∧ (B e:ℝ) ≤ m := by
    cases e <;> simp only [Good,B] at * <;> push_cast <;>
      constructor <;> exact_mod_cast (by omega)
  unfold digit n
  push_cast
  exact abs_le.mpr (by constructor <;> linarith)

def scaled (c : ℝ) (w : Field) : Field := fun i j => c * w i j

lemma scaleEnergy (m : ℕ) (c : ℝ) (w v : Field) : E m v (scaled c w) = c*E m v w := by
  simpa only [zero_mul, add_zero] using affineE m v w w c 0 0

lemma scaleDrop (c : ℝ) (w : Field) (e : Edge) : drop e (scaled c w) = c*drop e w := by
  cases e <;> unfold drop scaled <;> ring

def State (m : ℕ) (e : Edge) (d c : ℝ) (w : Field) : Prop :=
  ∀ v : Field, c*(E m w v - d*drop e w*drop e v) = E m U v

def Observed (m : ℕ) (e : Edge) (d c : ℝ) (z : Field) : Prop :=
  ∃ w o : Field, State m e d c w ∧ Reject m o ∧ z = fun i j => w i j + o i j

theorem state_exists (hm : 0 < m) {e : Edge} (he : Good m e) {d c : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 < c) : ∃ w, State m e d c w := by
  obtain ⟨w,hw⟩ := grid_repair hm he hd hd' U
  refine ⟨scaled c⁻¹ w, ?_⟩
  intro v
  rw [symmE m _ v,scaleEnergy,symmE m v w,scaleDrop, ← hw v]
  field_simp

/-- Only unreferenced measurements occur. The factors
4n, 4n, 4n², 4n² normalize drive and pickups to unit l¹ budgets. -/
theorem signals (hm : 0 < m) {e : Edge} (he : Good m e) {d c : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 < c)
    {z : Field} (hz : Observed m e d c z) :
    ∃ a : ℝ, d/c ≤ a ∧ a ≤ 4*d/c ∧
      |E m P z| = a ∧ E m V z = a*(A e:ℝ) ∧ E m (Q m) z = a*(digit m e:ℝ) := by
  obtain ⟨w,o,hw,ho,rfl⟩ := hz
  have hws : Responds m e d U (scaled c w) := by
    intro v
    rw [symmE m _ v,scaleEnergy,symmE m v w,scaleDrop, ← hw v]
    ring
  obtain ⟨p,hp,_,_,hg,hl,hu⟩ := grid_dipole hm he hd hd'
  let a := d / (1 - d*drop e p) / c
  have hlo : d/c ≤ a := div_le_div_of_nonneg_right hl hc.le
  have ha : 0 ≤ a := (div_nonneg hd hc.le).trans hlo
  have haux (v : Field) (h₁ : E m v U = 0) (h₂ : E m v o = 0) :
      E m v (fun i j => w i j + o i j) = a*drop e v := by
    have h₃ := grid_readout hp (by linarith) hws v
    rw [h₁,sub_zero,scaleEnergy,dU,mul_one] at h₃
    have h₄ := affineE m v w o 1 1 0
    simp only [one_mul, add_zero,h₂] at h₄
    rw [h₄]
    unfold a
    rw [div_mul_eq_mul_div,eq_div_iff hc.ne']
    linarith only [h₃]
  obtain ⟨hP,hV,hQ⟩ := cancel (cancelU m)
  obtain ⟨hP',hV',hQ'⟩ := cancel ho
  refine ⟨a,hlo,div_le_div_of_nonneg_right hu hc.le,?_,?_,?_⟩
  · rw [haux P hP hP',abs_mul,pabs,abs_of_nonneg ha,mul_one]
  · rw [haux V hV hV',dV]
  · rw [haux (Q m) hQ hQ',qdrop]

def raw (m : ℕ) (z v : Field) (k : ℝ) := E m v z / (4*n m*k)

/-- A difference less than t/(64 n³) on all normalized raw readings
forces the same edge, even with different bulk scales and different
admissible offsets in the two scenarios. -/
theorem robust_drift (hm : 0 < m) {e f : Edge} (he : Good m e) (hf : Good m f)
    {d d' c c' t : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : 0 < c)
    (hd' : 0 ≤ d') (hd1' : d' ≤ 1) (hc' : 0 < c') (ht : t ≤ d'/c')
    {z z' : Field} (hz : Observed m e d c z) (hz' : Observed m f d' c' z')
    (h : ∀ v k, (v = P ∧ k = 4*n m) ∨ ((v = V ∨ v = Q m) ∧ k = 4*(n m)^2) →
      |raw m z v k - raw m z' v k| < t/(64*(n m)^3)) :
    e = f := by
  obtain ⟨a,_,_,h₁,h₂,h₃⟩ := signals hm he hd hd1 hc hz
  obtain ⟨b,hb,_,h₁',h₂',h₃'⟩ := signals hm hf hd' hd1' hc' hz'
  have hn := npos m
  have h₀ : 4*n m*|a-b| < t := by
    rw [←h₁,←h₁']
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by positivity))
    have h0 := h P (4*n m) (.inl ⟨rfl,rfl⟩)
    simp only [raw,←sub_div,abs_div,abs_of_pos (show 0 < 4*n m*(4*n m) by positivity)] at h0
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h0
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^2 by positivity)
    linarith only [h0]
  have aux (v : Field) (hv : v = V ∨ v = Q m) : 4*|E m v z - E m v z'| < t := by
    have h1 := h v (4*(n m)^2) (.inr ⟨hv,rfl⟩)
    simp only [raw,←sub_div,abs_div,abs_of_pos (show 0 < 4*n m*(4*(n m)^2) by positivity)] at h1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^3 by positivity)
    linarith only [h1]
  have h2 := aux V (.inl rfl)
  have h3 := aux (Q m) (.inr rfl)
  rw [h₂,h₂'] at h2
  rw [h₃,h₃'] at h3
  have ha := stableDigit (A e) (A f) (ht.trans hb) hn (codeBound he).1 h₀ h2
  have hq := stableDigit (digit m e) (digit m f) (ht.trans hb) hn (digitBound he) h₀ h3
  unfold digit at hq
  exact address e f ha (by omega)

/-- One additional equal-offset voltage difference identifies the bulk
conductance and the loss. The input z is the raw, unscaled trace. -/
theorem fourth (hm : 3 ≤ m) {e : Edge} (he : Good m e) {d c : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 < c)
    {w o : Field} (hw : State m e d c w) (ho : Reject m o)
    (hk : o 2 0 = o 1 0) :
    let z : Field := fun i j => w i j + o i j
    let a := |E m P z|
    ∃ p : Field, (∀ v, E m p v = drop e v) ∧
      z 2 0 - z 1 0 - a * (p 2 0 - p 1 0) = 1/c ∧
      d = (a*c)/(1+a*c*drop e p) := by
  intro z a
  have hws : Responds m e d U (scaled c w) := by
    intro v
    rw [symmE m _ v,scaleEnergy,symmE m v w,scaleDrop, ← hw v]
    ring
  obtain ⟨p,hp,_,_,hg,hl,_⟩ := grid_dipole (by omega) he hd hd'
  let g := d / (1 - d*drop e p)
  have hden : 1 - d*drop e p ≠ 0 := by linarith
  have hg0 : 0 ≤ g := hd.trans hl
  have h₀ := grid_readout hp hden hws P
  rw [scaleEnergy,(cancel (cancelU m)).1,sub_zero,dU,mul_one] at h₀
  have ha : a*c = g := by
    have hz : E m P z = E m P w := by
      simpa only [z,one_mul,add_zero,(cancel ho).1] using affineE m P w o 1 1 0
    have hs := congrArg (fun r : ℝ => |r|) h₀
    change |c * E m P w| = |g * drop e P| at hs
    rw [abs_mul,abs_mul,abs_of_pos hc,abs_of_nonneg hg0,pabs,mul_one] at hs
    unfold a
    rw [hz,mul_comm]
    exact hs
  refine ⟨p,hp,?_,?_⟩
  · obtain ⟨v,hv,_⟩ := grid_dipole (m:=m) (by omega) (e:=.H 1 0)
      ⟨by omega,by omega⟩ (d:=1) (by norm_num) le_rfl
    have hh := grid_readout hp hden hws v
    rw [scaleEnergy,hv,hv,dU e,mul_one,← hp v,symmE,hv] at hh
    change c*(w 2 0-w 1 0) - (U 2 0-U 1 0) = g*(p 2 0-p 1 0) at hh
    rw [show U 2 0-U 1 0 = 1 by norm_num [U],←ha] at hh
    unfold z
    rw [hk,eq_div_iff hc.ne']
    linarith only [hh]
  · rw [ha]
    have hu : 1+g*drop e p = 1/(1-d*drop e p) := by
      unfold g
      field_simp
    rw [hu]
    unfold g
    field_simp

#print axioms fourth
#print axioms budgets
#print axioms cancel
#print axioms state_exists
#print axioms signals
#print axioms robust_drift
end
end Grid.Offset

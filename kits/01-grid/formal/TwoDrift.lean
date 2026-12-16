import Drift
import Two
import PackedPhysical

/-!
# Two raw channels in the presence of drift

The lower design cancels every allowed offset without baseline data.
The upper obstruction uses zero additive offsets and a common bulk
conductance for its two alternatives, but allows different drives.
-/
namespace Grid.Offset
open Grid
noncomputable section
set_option maxHeartbeats 1800000
variable {m : ℕ}

def J (m : ℕ) : Field := fun x y => V x y + 2*(m:ℝ) * Q m x y
def K (m : ℕ) (e : Edge) : ℤ := packed m e - 2*(m:ℤ)^2

lemma jEnergy (m : ℕ) (z : Field) :
    E m (J m) z = E m V z + 2*(m:ℝ)*E m (Q m) z := by
  rw [symmE]
  have h := affineE m z V (Q m) 1 (2*(m:ℝ)) 0
  rw [symmE m V z, symmE m (Q m) z]
  simpa only [J,one_mul,add_zero] using h

theorem jBudget (m : ℕ) : Controlled m (J m) (8*(n m)^3) := by
  intro z b hb hz
  rw [jEnergy]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(m:ℝ) by positivity)]
  apply (add_le_add (controlV m z b hb hz)
    (mul_le_mul_of_nonneg_left ((budgets m).2.2 z b hb hz)
      (show 0 ≤ 2*(m:ℝ) by positivity))).trans
  have h : 0 ≤ 4*(n m)^2*b := by positivity
  unfold n at *
  linarith only [h]

theorem jSignal (hm : 0 < m) {e : Edge} (he : Good m e)
    {d c : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : 0 < c)
    {z : Field} (hz : Observed m e d c z) :
    d/c ≤ |E m P z| ∧ E m (J m) z = |E m P z| * (K m e : ℝ) := by
  obtain ⟨a,h,_,hP,hV,hQ⟩ := signals hm he hd hd1 hc hz
  rw [jEnergy,hP,hV,hQ,K,packed,digit]
  push_cast
  exact ⟨h,by ring⟩

lemma kBound {e : Edge} (he : Good m e) : |(K m e : ℝ)| ≤ 2 * (n m)^2 := by
  have h : 0 ≤ (B e:ℝ) ∧ (B e:ℝ) ≤ m := by
    cases e <;> simp only [Good,B] at * <;> push_cast <;>
      constructor <;> exact_mod_cast (by omega)
  have a := abs_le.mp (codeBound he).1
  have b := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) m)
  have c := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h.1
  unfold n at a
  unfold K packed n
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem twoDrift (hm : 0 < m) {e f : Edge} (he : Good m e) (hf : Good m f)
    {d d' c c' t : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : 0 < c)
    (hd' : 0 ≤ d') (hd1' : d' ≤ 1) (hc' : 0 < c') (ht : t ≤ d'/c')
    {z z' : Field} (hz : Observed m e d c z) (hz' : Observed m f d' c' z')
    (h0 : |raw m z P (4*n m) - raw m z' P (4*n m)| < t/(128*(n m)^4))
    (h1 : |raw m z (J m) (8*(n m)^3) - raw m z' (J m) (8*(n m)^3)| < t/(128*(n m)^4)) :
    e = f := by
  have h := jSignal hm he hd hd1 hc hz
  have h' := jSignal hm hf hd' hd1' hc' hz'
  have hn := npos m
  simp only [raw, ←sub_div, abs_div, abs_of_pos
    (show 0 < 4*n m*(4*n m) by positivity)] at h0
  simp only [raw, ←sub_div, abs_div, abs_of_pos
    (show 0 < 4*n m*(8*(n m)^3) by positivity)] at h1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h0 h1
  have hlow : 4*(n m)^2 * abs (|E m P z| - |E m P z'|) < t := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by positivity))
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^2 by positivity)
    linarith only [h0,mul_nonneg (abs_nonneg (E m P z-E m P z'))
      (show 0 ≤ (n m)^4 by positivity)]
  have hhigh : 4*|E m (J m) z-E m (J m) z'| < t := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 32*(n m)^4 by positivity)
    linarith only [h1]
  rw [h.2,h'.2] at hhigh
  have hk := stableDigit (K m e) (K m f) (ht.trans h'.1)
    (by positivity : 0 < (n m)^2) (kBound he) hlow hhigh
  exact packInjective he hf (sub_left_inj.mp hk)

/-- A general raw experiment with a common conductance c. -/
def BulkState (m : ℕ) (e : Edge) (d c : ℝ) (u w : Field) :=
  ∀ v : Field, c*(E m w v-d*drop e w*drop e v) = E m u v

def BulkClose (m : ℕ) (e f : Edge) (d d' c z : ℝ) (u v : Field) :=
  ∃ w w' : Field, BulkState m e d c u w ∧ BulkState m f d' c u w' ∧
    |E m v w-E m v w'| < z

private lemma bulkScale {e f : Edge} {d d' c z : ℝ} {u v : Field} (hc : 0 < c)
    (h : TransferClose m e f d d' z u v) :
    BulkClose m e f d d' (1/c) (c*z) u v := by
  obtain ⟨⟨w,w',hw,hw'⟩,hgap⟩ := h
  have hs {a : Edge} {b : ℝ} {p : Field} (hp : Responds m a b u p) :
      BulkState m a b (1/c) u (scaled c p) := by
    intro q
    rw [symmE m _ q,scaleEnergy,symmE m q p,scaleDrop,←hp q]
    field_simp
    ring
  refine ⟨_,_,hs hw,hs hw',?_⟩
  rw [scaleEnergy,scaleEnergy,←mul_sub,abs_mul,abs_of_pos hc]
  exact mul_lt_mul_of_pos_left (hgap w w' hw hw') hc

/-- Even restricting both scenarios to the same unknown scale and no
additive offsets, every two-transfer design has an ambiguity of this order. -/
theorem twoDriftCeiling (hm : 31 ≤ m) {u v u' v' : Field}
    (hu : Controlled m u 1) (hv : Controlled m v 1)
    (hu' : Controlled m u' 1) (hv' : Controlled m v' 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ (e f : Edge) (d d' c : ℝ), Good m e ∧ Good m f ∧ e ≠ f ∧ 0 < c ∧
      0 < d ∧ d ≤ 1 ∧ 0 < d' ∧ d' ≤ 1 ∧ t ≤ d/c ∧ t ≤ d'/c ∧
      BulkClose m e f d d' c (1000000000*t/(n m)^4) u v ∧
      BulkClose m e f d d' c (1000000000*t/(n m)^4) u' v' := by
  obtain ⟨e,f,d,d',he,hf,hne,hd,hd1,hd',hd1',x,y⟩ :=
    twoTransferCeiling hm hu hv hu' hv'
  have h : 0 < 10*t := by positivity
  have hh (a : ℝ) (ha : 1/10 ≤ a) : t ≤ a / (1/(10*t)) := by
    rw [one_div, div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right ha ht.le]
  refine ⟨e,f,d,d',1/(10*t),he,hf,hne,by positivity,by linarith,hd1,
    by linarith,hd1',hh d hd,hh d' hd',?_⟩
  rw [show 1000000000*t/(n m)^4 = 10*t*(100000000/((m:ℝ)+1)^4) by unfold n; ring]
  exact ⟨bulkScale h x,bulkScale h y⟩

#print axioms jBudget
#print axioms jSignal
#print axioms twoDrift
#print axioms twoDriftCeiling
end
end Grid.Offset

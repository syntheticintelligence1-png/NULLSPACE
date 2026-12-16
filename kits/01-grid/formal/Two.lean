import Decode
import Bridge

/-!
# Two scalar boundary readings from one drive

On the (m+1) × (m+1) mesh, the unit-budget drive is U/(4n).
Use the two boundary functionals associated to U/(4n) and (V+4mW)/(16n³).
The first reading recovers the gain and the second encodes an integer
whose radix exceeds the entire range of the signed digit A.
All observables below are changes relative to the intact mesh.
-/
noncomputable section
namespace Grid
open Finset Edge
set_option maxHeartbeats 1500000

def packed (m : ℕ) (e : Edge) : ℤ := A e + 4 * (m : ℤ) * B e

def Pack (m : ℕ) : Field := fun x y => V x y + 4 * (m : ℝ) * W x y

@[simp] theorem dPack (m : ℕ) (e : Edge) :
    drop e (Pack m) = (packed m e : ℝ) := by
  have h : drop e (Pack m) = drop e V + 4 * (m : ℝ) * drop e W := by
    cases e <;> simp only [drop, Pack] <;> ring
  simp [h, packed]

private lemma lineLinear (m : ℕ) (u v w : ℕ → ℝ) (c : ℝ) :
    line m (fun x => u x + c * v x) w = line m u w + c * line m v w := by
  simp only [line, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Every packed readout is a fixed linear combination of boundary sums. -/
theorem pickupPack (m : ℕ) (w : Field) :
    E m (Pack m) w = E m V w + 4 * (m : ℝ) * E m W w := by
  have h (i : ℕ) : Pack m i = fun j => V i j + 4 * (m : ℝ) * W i j := rfl
  simp only [E, h, lineLinear, sum_add_distrib, ← mul_sum]
  ring

/-- The readout is bounded solely by the voltages on the rim. -/
theorem controlPack (m : ℕ) : Controlled m (Pack m) (16*(n m)^3) := by
  intro w z hz hw
  rw [pickupPack]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*(m:ℝ) by positivity)]
  apply (add_le_add (controlV m w z hz hw)
    (mul_le_mul_of_nonneg_left (controlW m w z hz hw)
      (show 0 ≤ 4*(m:ℝ) by positivity))).trans
  have hz' : 0 ≤ 12 * (n m)^2 * z := by positivity
  unfold n at *
  linarith only [hz']

private theorem packDigits {m : ℕ} {e : Edge} (h : Good m e) :
    |A e| < 2 * (m : ℤ) ∧ |B e| ≤ (m : ℤ) := by
  cases e <;> simp only [Good, A, B, abs_lt, abs_le] at * <;> omega

theorem packInjective {m : ℕ} {e f : Edge} (he : Good m e) (hf : Good m f)
    (h : packed m e = packed m f) : e = f := by
  unfold packed at h
  have hb : B e = B f := by
    by_contra hne
    have step := Int.one_le_abs (sub_ne_zero.mpr hne)
    have lower := mul_le_mul_of_nonneg_left step (show 0 ≤ 4*(m:ℤ) by positivity)
    rw [mul_one, show 4*(m:ℤ)*|B e - B f| = |4*(m:ℤ)*(B e-B f)| by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*(m:ℤ) by positivity)], mul_sub] at lower
    rw [show 4*(m:ℤ)*B e-4*(m:ℤ)*B f=A f-A e by linarith] at lower
    have upper := lower.trans (abs_sub _ _)
    linarith [(packDigits he).1, (packDigits hf).1]
  rw [hb] at h
  exact address e f (add_right_cancel h) hb

theorem packBound {m : ℕ} {e : Edge} (he : Good m e) :
    |(packed m e : ℝ)| ≤ 2 * (4*(n m)^2) := by
  unfold packed
  push_cast
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*(m:ℝ) by positivity)]
  apply (add_le_add (codeBound he).1
    (mul_le_mul_of_nonneg_left (codeBound he).2
      (show 0 ≤ 4*(m:ℝ) by positivity))).trans
  unfold n
  linarith [Nat.cast_nonneg (α := ℝ) m]

def Y0 (m : ℕ) (w : Field) := observation m w U (4*n m)
def Y1 (m : ℕ) (w : Field) := observation m w (Pack m) (16*(n m)^3)

/-- Normalized two-output formula for every solution of Kirchhoff's equations. -/
theorem twoFormula {m : ℕ} {e : Edge} {p w : Field} {d : ℝ}
    (hp : ∀ v, E m p v = drop e v) (hne : 1-d*drop e p ≠ 0)
    (hw : Responds m e d U w) :
    Y0 m w = (d / (1-d*drop e p)) / (16 * (n m)^2) ∧
    Y1 m w = (d / (1-d*drop e p)) * packed m e / (64 * (n m)^4) := by
  have h := grid_readout hp hne hw
  simp only [Y0, Y1, observation, h, dU, dPack, mul_one]
  constructor <;> ring

/-- A known location allows stable inversion of the conductance loss. -/
theorem lossControl {m : ℕ} {e : Edge} {d d' : ℝ} {w w' : Field}
    (hm : 0 < m) (he : Good m e)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd' : 0 ≤ d') (hd1' : d' ≤ 1)
    (hw : Responds m e d U w) (hw' : Responds m e d' U w') :
    |d-d'| ≤ 16*(n m)^2 * |Y0 m w - Y0 m w'| := by
  obtain ⟨p,hp,hr,hr',ha,_,_⟩ := grid_dipole hm he hd hd1
  have hA : 0 < 1 - d * drop e p := by linarith
  have hB : 0 < 1 - d' * drop e p := by nlinarith
  have hn := npos m
  rw [(twoFormula hp hA.ne' hw).1, (twoFormula hp hB.ne' hw').1,
    ← sub_div, abs_div, abs_of_pos (show 0 < 16*(n m)^2 by positivity),
    mul_div_cancel₀ _ (by positivity)]
  rw [div_sub_div _ _ hA.ne' hB.ne',
    show d*(1-d'*drop e p)-(1-d*drop e p)*d' = d-d' by ring,
    abs_div, abs_of_pos (mul_pos hA hB)]
  apply le_div_iff₀ (mul_pos hA hB) |>.mpr
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀
    (by nlinarith) hB.le (by nlinarith))

/-- If the two normalized readings agree to within t/(256n⁴), then the
    locations coincide, and the first reading controls the severity error.
    A lower bound on just the second loss suffices. -/
theorem twoStable {m : ℕ} {e f : Edge} {d d' t : ℝ} {w w' : Field}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd' : 0 ≤ d') (hd1' : d' ≤ 1) (ht : t ≤ d')
    (hw : Responds m e d U w) (hw' : Responds m f d' U w')
    (h0 : |Y0 m w - Y0 m w'| < t / (256 * (n m)^4))
    (h1 : |Y1 m w - Y1 m w'| < t / (256 * (n m)^4)) :
    e = f ∧ |d-d'| ≤ 16*(n m)^2 * |Y0 m w - Y0 m w'| := by
  obtain ⟨p,hp,_,_,ha,_,_⟩ := grid_dipole hm he hd hd1
  obtain ⟨q,hq,_,_,hb,hb',_⟩ := grid_dipole hm hf hd' hd1'
  have hA := twoFormula hp (by linarith) hw
  have hB := twoFormula hq (by linarith) hw'
  have hn := npos m
  rw [hA.1, hB.1, ← sub_div, abs_div,
    abs_of_pos (show 0 < 16*(n m)^2 by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)] at h0
  rw [hA.2, hB.2, ← sub_div, abs_div,
    abs_of_pos (show 0 < 64*(n m)^4 by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have eq : e = f := by
    apply packInjective he hf
    apply stableDigit (a := d / (1-d*drop e p)) (packed m e) (packed m f)
      (ht.trans hb') (by positivity) (packBound he)
    · apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^2 by positivity)
      linarith only [h0]
    · apply lt_of_mul_lt_mul_right _ (show 0 ≤ 64*(n m)^4 by positivity)
      linarith only [h1]
  subst f
  exact ⟨rfl, lossControl hm he hd hd1 hd' hd1' hw hw'⟩

theorem twoExact {m : ℕ} {e f : Edge} {d d' : ℝ} {w w' : Field}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd' : 0 < d') (hd1' : d' ≤ 1)
    (hw : Responds m e d U w) (hw' : Responds m f d' U w')
    (h0 : Y0 m w = Y0 m w') (h1 : Y1 m w = Y1 m w') :
    e = f ∧ d = d' := by
  have hn := npos m
  have hs := twoStable hm he hf hd hd1 hd'.le hd1' (le_refl d') hw hw'
    (by rw [h0,sub_self,abs_zero]; positivity)
    (by rw [h1,sub_self,abs_zero]; positivity)
  have h := hs.2
  rw [h0, sub_self, abs_zero, mul_zero] at h
  exact ⟨hs.1, sub_eq_zero.mp (abs_nonpos_iff.mp h)⟩

#print axioms pickupPack
#print axioms controlPack
#print axioms twoFormula
#print axioms twoStable
#print axioms twoExact

end Grid

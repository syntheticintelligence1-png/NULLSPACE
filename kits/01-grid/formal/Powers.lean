import Pairs
import Two

/-!
Power-only boundary designs. All fields below are already scaled to a
unit l1 budget. The same current pattern drives and reads each experiment.
The shift by U keeps each edge increment positive before squaring.
-/
noncomputable section
namespace Grid.Power
open Grid Grid.Edge

set_option maxHeartbeats 2200000
variable {m : ℕ}

def base (m : ℕ) : Field := fun i j => (1/(4*n m))*U i j

def shift (m : ℕ) (N : ℝ) (F : Field) : Field :=
  fun i j => 1/(8*n m)*U i j + 1/(8*n m*N)*F i j

def delta (m : ℕ) (F w : Field) := E m F w - E m F F

theorem baseBudget (m : ℕ) : Controlled m (base m) 1 := by
  intro v z hz hv
  have hn := npos m
  rw [symmE]
  have h : E m v (base m) = 1/(4*n m) * E m U v := by
    simpa only [zero_mul,add_zero,symmE m v U] using affineE m v U U (1/(4*n m)) 0 0
  rw [h,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/(4*n m))]
  apply (mul_le_mul_of_nonneg_left (controlU m v z hz hv) (by positivity : (0:ℝ) ≤ 1/(4*n m))).trans
  field_simp


theorem shiftBudget (F : Field) (N : ℝ) (hN : 0 < N)
    (hc : Controlled m F (2*n m*N)) : Controlled m (shift m N F) 1 := by
  intro v z hz hv
  have hn := npos m
  rw [symmE]
  have h : E m v (shift m N F) = 1/(8*n m)*E m U v + 1/(8*n m*N)*E m F v := by
    simpa only [add_zero,symmE m v U,symmE m v F] using
      affineE m v U F (1/(8*n m)) (1/(8*n m*N)) 0
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/(8*n m)),
      abs_of_pos (by positivity : (0:ℝ) < 1/(8*n m*N))]
  apply (add_le_add (mul_le_mul_of_nonneg_left (controlU m v z hz hv) (by positivity : (0:ℝ) ≤ 1/(8*n m)))
    (mul_le_mul_of_nonneg_left (hc v z hz hv) (by positivity : (0:ℝ) ≤ 1/(8*n m*N)))).trans
  rw [show 1/(8*n m)*(4*n m*z)+1/(8*n m*N)*(2*n m*N*z) = (3:ℝ)/4*z by field_simp; ring]
  linarith

theorem budgets (m : ℕ) :
    Controlled m (base m) 1 ∧
    Controlled m (shift m (4*n m) V) 1 ∧
    Controlled m (shift m (4*n m) W) 1 ∧
    Controlled m (shift m (8*(n m)^2) (Pack m)) 1 := by
  have hn := npos m
  refine ⟨baseBudget _,shiftBudget _ _ (by positivity) ?_,
    shiftBudget _ _ (by positivity) ?_,shiftBudget _ _ (by positivity) ?_⟩
  · intro v z hz hv
    apply (controlV m v z hz hv).trans
    nlinarith only [show 0 ≤ (n m)^2*z by positivity]
  · intro v z hz hv
    apply (controlW m v z hz hv).trans
    nlinarith only [show 0 ≤ (n m)^2*z by positivity]
  · convert controlPack m using 1
    ring

theorem baseDrop (e : Edge) : drop e (base m) = 1/(4*n m) := by
  have h : drop e (base m) = 1/(4*n m)*drop e U := by
    cases e <;> simp only [base,drop] <;> ring
  rw [h,dU,mul_one]

theorem shiftDrop (e : Edge) (F : Field) (N : ℝ) (hN : 0 < N) :
    drop e (shift m N F) = (N + drop e F)/(8*n m*N) := by
  have hn := npos m
  have h : drop e (shift m N F) = 1/(8*n m)*drop e U + 1/(8*n m*N)*drop e F := by
    cases e <;> simp only [shift,drop] <;> ring
  rw [h,dU]
  field_simp

theorem packedTight {e : Edge} (he : Good m e) : |(packed m e : ℝ)| ≤ 4*(n m)^2 := by
  have h : |(B e:ℝ)| ≤ m := by
    cases e <;> simp only [Good,B] at * <;> push_cast <;>
      rw [abs_of_nonneg (by positivity)] <;> exact_mod_cast (by omega)
  unfold packed
  push_cast
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(m:ℝ) by positivity)]
  apply (add_le_add (codeBound he).1 (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*(m:ℝ)))).trans
  unfold n
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem squareDigit {a b t N : ℝ} (i j : ℤ)
    (ht : 0 < t) (hb : t ≤ b) (hN : 0 < N)
    (hi : 2*|(i:ℝ)| ≤ N) (hj : 2*|(j:ℝ)| ≤ N)
    (h0 : 8*N*|a-b| < t)
    (h1 : 2*|a*(N+i)^2-b*(N+j)^2| < t*N) : i = j := by
  by_contra neq
  have hij : (1:ℝ) ≤ |(i:ℝ)-j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr neq)
  have hi' := abs_le.mp (show |(i:ℝ)| ≤ N/2 by linarith)
  have hj' := abs_le.mp (show |(j:ℝ)| ≤ N/2 by linarith)
  have hdiff : N ≤ |(N+i)^2 - (N+j)^2| := by
    rw [show (N+i)^2-(N+j)^2 = ((i:ℝ)-j)*(2*N+i+j) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 2*N+i+j)]
    exact le_trans (show N ≤ 2*N+i+j by linarith)
      (le_mul_of_one_le_left (by linarith) hij)
  have hc : |(N+i)^2| ≤ 4*N^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ N-i by linarith) (show 0 ≤ 3*N+i by linarith)]
  have hmajor : t*N ≤ |b*((N+i)^2-(N+j)^2)| := by
    rw [abs_mul,abs_of_pos (ht.trans_le hb)]
    exact mul_le_mul hb hdiff hN.le (ht.trans_le hb).le
  rw [show b*((N+i)^2-(N+j)^2) =
    (a*(N+i)^2-b*(N+j)^2)+(b-a)*(N+i)^2 by ring] at hmajor
  have h := hmajor.trans (abs_add_le _ _)
  rw [abs_mul,abs_sub_comm b a] at h
  linarith only [h,h1,mul_le_mul_of_nonneg_left hc (abs_nonneg (a-b)),mul_lt_mul_of_pos_right h0 hN]

/-- Difference in any admissible pair of power observations implies
agreement of one integer digit. This statement quantifies over actual
post-fault potentials, including the two independent drives. -/
theorem digitFromPowers {e f : Edge} {d d' t N : ℝ} {F u u' w w' : Field} {i j : ℤ}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 < t) (htd : t ≤ d') (hd1' : d' ≤ 1)
    (hN : 0 < N) (hi : 2*|(i:ℝ)| ≤ N) (hj : 2*|(j:ℝ)| ≤ N)
    (hei : drop e F = i) (hfj : drop f F = j)
    (hu : Responds m e d (base m) u) (hu' : Responds m f d' (base m) u')
    (hw : Responds m e d (shift m N F) w) (hw' : Responds m f d' (shift m N F) w')
    (h0 : |delta m (base m) u - delta m (base m) u'| < t/(128*(n m)^2*N))
    (h1 : |delta m (shift m N F) w - delta m (shift m N F) w'| < t/(128*(n m)^2*N)) : i = j := by
  obtain ⟨p,hp,_,_,ha,_,_⟩ := grid_dipole hm he hd hd1
  obtain ⟨q,hq,_,_,hb,hb',_⟩ := grid_dipole hm hf (ht.trans_le htd).le hd1'
  have hne : 1-d*drop e p ≠ 0 := by linarith
  have hne' : 1-d'*drop f q ≠ 0 := by linarith
  let a := d/(1-d*drop e p)
  let b := d'/(1-d'*drop f q)
  have hn := npos m
  apply squareDigit (a := a) (b := b) i j ht (htd.trans hb') hN hi hj
  · rw [delta,delta,grid_readout hp hne hu,grid_readout hq hne' hu',baseDrop,baseDrop] at h0
    change |a * _ * _ - b * _ * _| < _ at h0
    rw [show a * (1/(4*n m)) * (1/(4*n m)) - b * (1/(4*n m)) * (1/(4*n m)) =
        (a-b)/(16*(n m)^2) by ring,abs_div, abs_of_pos (show 0 < 16*(n m)^2 by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)] at h0
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^2 by positivity)
    linarith only [h0]
  · rw [delta,delta,grid_readout hp hne hw,grid_readout hq hne' hw',
      shiftDrop e F N hN,shiftDrop f F N hN,hei,hfj] at h1
    change |a * _ * _ - b * _ * _| < _ at h1
    rw [show a * ((N+i)/(8*n m*N)) * ((N+i)/(8*n m*N)) -
          b * ((N+j)/(8*n m*N)) * ((N+j)/(8*n m*N)) =
      (a*(N+i)^2 - b*(N+j)^2)/(64*(n m)^2*N^2) by ring,abs_div,
      abs_of_pos (show 0 < 64*(n m)^2*N^2 by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 64*(n m)^2*N by positivity)
    linarith only [h1]

/-- Two powers suffice with location separation at least t/(1024 n⁴). -/
theorem twoPowers {e f : Edge} {d d' t : ℝ} {u u' w w' : Field}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 < t) (htd : t ≤ d') (hd1' : d' ≤ 1)
    (hu : Responds m e d (base m) u) (hu' : Responds m f d' (base m) u')
    (hw : Responds m e d (shift m (8*(n m)^2) (Pack m)) w)
    (hw' : Responds m f d' (shift m (8*(n m)^2) (Pack m)) w')
    (h0 : |delta m (base m) u - delta m (base m) u'| < t/(1024*(n m)^4))
    (h1 : |delta m (shift m (8*(n m)^2) (Pack m)) w -
      delta m (shift m (8*(n m)^2) (Pack m)) w'| < t/(1024*(n m)^4)) : e = f := by
  have hn := npos m
  rw [show 1024*(n m)^4 = 128*(n m)^2*(8*(n m)^2) by ring] at h0 h1
  apply packInjective he hf
  exact digitFromPowers hm he hf hd hd1 ht htd hd1' (by positivity)
    (by linarith only [packedTight he]) (by linarith only [packedTight hf])
    (dPack m e) (dPack m f) hu hu' hw hw' h0 h1

/-- Three powers attain location separation at least t/(512 n³). -/
theorem threePowers {e f : Edge} {d d' t : ℝ} {u u' v v' w w' : Field}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 < t) (htd : t ≤ d') (hd1' : d' ≤ 1)
    (hu : Responds m e d (base m) u) (hu' : Responds m f d' (base m) u')
    (hv : Responds m e d (shift m (4*n m) V) v)
    (hv' : Responds m f d' (shift m (4*n m) V) v')
    (hw : Responds m e d (shift m (4*n m) W) w)
    (hw' : Responds m f d' (shift m (4*n m) W) w')
    (h0 : |delta m (base m) u - delta m (base m) u'| < t/(512*(n m)^3))
    (h1 : |delta m (shift m (4*n m) V) v - delta m (shift m (4*n m) V) v'| < t/(512*(n m)^3))
    (h2 : |delta m (shift m (4*n m) W) w - delta m (shift m (4*n m) W) w'| < t/(512*(n m)^3)) :
    e = f := by
  have hn := npos m
  rw [show 512*(n m)^3 = 128*(n m)^2*(4*n m) by ring] at h0 h1 h2
  apply address
  · exact digitFromPowers hm he hf hd hd1 ht htd hd1' (by positivity)
      (by linarith only [(codeBound he).1]) (by linarith only [(codeBound hf).1])
      (dV e) (dV f) hu hu' hv hv' h0 h1
  · exact digitFromPowers hm he hf hd hd1 ht htd hd1' (by positivity)
      (by linarith only [(codeBound he).2]) (by linarith only [(codeBound hf).2])
      (dW e) (dW f) hu hu' hw hw' h0 h2

#print axioms budgets
#print axioms twoPowers
#print axioms threePowers
end Grid.Power

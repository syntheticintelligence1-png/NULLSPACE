import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/-!
# Integer obstruction for the four-pair proof

The analytic estimates and the reduction from a grid to two corner Taylor
series are in the paper. The finite obstruction below applies whenever
the specified remainder, radius and smallness bounds hold. R and S are
the squared radii minus 5/4, the smallest possible squared radius.
-/
noncomputable section
namespace Four
set_option maxHeartbeats 1600000

def quartic (X Y : ℝ) := X - 3*Y - 1/4

def sixth (X Y : ℝ) := X^2 - 10*X*Y + 5*Y^2

def eighth (X Y : ℝ) := X^3 - 21*X^2*Y + 35*X*Y^2 - 7*Y^3

def h4 (x y : ℝ) := x^4 - 6*x^2*y^2 + y^4 - x^2 - y^2

theorem harmonic_h4 (x y : ℝ) :
    h4 (x+1) y + h4 (x-1) y + h4 x (y+1) + h4 x (y-1) = 4*h4 x y := by
  unfold h4
  ring

theorem increment_h4 (x y : ℝ) :
    h4 (x+1/2) y - h4 (x-1/2) y = 4*x*quartic (x^2) (y^2) := by
  unfold h4 quartic
  ring

theorem quantized (x j : ℤ) :
    quartic ((x:ℝ)^2) (((j:ℝ)+1/2)^2) = ((x^2-3*j*(j+1)-1 : ℤ):ℝ) := by
  unfold quartic
  push_cast
  ring

def h6 (x y : ℝ) :=
  x^6 - 15*x^4*y^2 + 15*x^2*y^4 - y^6 - 5*(x^4-y^4)

def h8 (x y : ℝ) :=
  x^8 - 28*x^6*y^2 + 70*x^4*y^4 - 28*x^2*y^6 + y^8 -
    14*(x^6+y^6) + 70*(x^4*y^2+x^2*y^4) +
    70/3*(x^4+y^4) - 31/3*(x^2+y^2)

theorem harmonic_h6 (x y : ℝ) :
    h6 (x+1) y + h6 (x-1) y + h6 x (y+1) + h6 x (y-1) = 4*h6 x y := by
  unfold h6
  ring

theorem harmonic_h8 (x y : ℝ) :
    h8 (x+1) y + h8 (x-1) y + h8 x (y+1) + h8 x (y-1) = 4*h8 x y := by
  unfold h8
  ring

theorem increment_h6 (x y : ℝ) :
    h6 (x+1/2) y - h6 (x-1/2) y =
      6*x*(sixth (x^2) (y^2) - 5/2*(x^2+y^2) - 37/48) := by
  unfold h6 sixth
  ring

theorem increment_h8 (x y : ℝ) :
    h8 (x+1/2) y - h8 (x-1/2) y =
      8*x*(eighth (x^2) (y^2) - 35/4*x^4 + 35/2*x^2*y^2 +
      105/4*y^4 + 161/48*x^2 + 119/16*y^2 - 59/192) := by
  unfold h8 eighth
  ring

def sixthFull (X Y : ℝ) := sixth X Y - 5/2*(X+Y) - 37/48

def eighthFull (X Y : ℝ) := eighth X Y - 35/4*X^2 + 35/2*X*Y +
      105/4*Y^2 + 161/48*X + 119/16*Y - 59/192

def correction (X Y : ℝ) :=
  eighthFull X Y - 2*quartic X Y*sixthFull X Y

def poly (P R : ℝ) :=
  -P^3 - P^2/4 + P*R^2 - 3*P*R/4 - 23*P/12 - R^3 - 4*R^2 - 3*R

theorem angular (X Y : ℝ) :
    correction X Y = poly (quartic X Y) (X+Y-5/4) := by
  unfold correction poly quartic sixthFull eighthFull sixth eighth
  ring

lemma paired_identity (P R S : ℝ) :
    poly P R + poly (-P) S =
      -(R-P)*R^2 - S^3 - P*S^2 - 4*R^2 - 29*S^2/8 - P^2/8 -
        3*(P-S)^2/8 - 3*P*R/4 - 3*(R+S) := by
  unfold poly
  ring

theorem paired_negative {P R S : ℝ}
    (hp : 0 ≤ P) (hpr : P ≤ R) :
    poly P R + poly (-P) S ≤ -(S^3 + 3*(R+S)) := by
  have hr := hp.trans hpr
  rw [paired_identity]
  linarith only [mul_nonneg (sub_nonneg.mpr hpr) (sq_nonneg R),
    mul_nonneg hp (sq_nonneg S), sq_nonneg R, sq_nonneg S, sq_nonneg P,
    sq_nonneg (P-S), mul_nonneg hp hr]

/-- No cancellation of the two scaled corner expansions is possible
under quantitative versions of the paper's little-o estimates.
The first bound is the smallness of the total correction, including
the error. The second is a relative bound on the error alone. -/
theorem obstruction {X Y X' Y' a err : ℝ}
    (hp : ∃ p : ℤ, quartic X Y = (p:ℝ))
    (hq : ∃ q : ℤ, quartic X' Y' = (q:ℝ))
    (hy : 1/4 ≤ Y) (hy' : 1/4 ≤ Y')
    (ha : 0 < a)
    (hsmall : |a*(correction X Y + correction X' Y') + err| < 1)
    (herr : |err| < a*(min ((X+Y-5/4)^3) ((X'+Y'-5/4)^3) +
        3*((X+Y-5/4)+(X'+Y'-5/4)))) :
    quartic X Y + quartic X' Y' +
      (a*(correction X Y + correction X' Y') + err) ≠ 0 := by
  intro hc
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  have hi : |((p+q : ℤ):ℝ)| < 1 := by
    rw [Int.cast_add, ← hp, ← hq, show quartic X Y + quartic X' Y' =
        -(a*(correction X Y+correction X' Y')+err) by linarith only [hc], abs_neg]
    exact hsmall
  have hi' : |p+q| < (1:ℤ) := by exact_mod_cast hi
  have he : p+q=0 := by
    rw [abs_lt] at hi'
    omega
  have hsum : quartic X Y + quartic X' Y'=0 := by
    rw [hp, hq, ← Int.cast_add, he, Int.cast_zero]
  have hneg : correction X Y + correction X' Y' ≤
      -(min ((X+Y-5/4)^3) ((X'+Y'-5/4)^3) +
        3*((X+Y-5/4)+(X'+Y'-5/4))) := by
    rw [angular, angular]
    rcases le_total 0 (quartic X Y) with h | h
    · rw [show quartic X' Y' = -quartic X Y by linarith only [hsum]]
      have hr : quartic X Y ≤ X+Y-5/4 := by unfold quartic; linarith only [hy]
      exact (paired_negative h hr).trans (neg_le_neg (add_le_add_right (min_le_right _ _) _))
    · rw [show quartic X Y = -quartic X' Y' by linarith only [hsum],
        add_comm (poly _ _), add_comm (X+Y-5/4)]
      have hs : quartic X' Y' ≤ X'+Y'-5/4 := by unfold quartic; linarith only [hy']
      have h' : 0 ≤ quartic X' Y' := by linarith only [hsum, h]
      exact (paired_negative h' hs).trans (neg_le_neg (add_le_add_right (min_le_left _ _) _))
  linarith only [hc, hsum, mul_le_mul_of_nonneg_left hneg ha.le, (abs_lt.mp herr).2]

end Four

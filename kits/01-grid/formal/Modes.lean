import Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Stability of a signed orientation channel and two ratio channels

This module takes the amplitude and ratio estimates as hypotheses.
It also proves the cosine-grid separation independently of the network.
-/
namespace Grid.Mode
noncomputable section
set_option maxHeartbeats 1200000

/-- A normalized pair of ratios, in the order used for decoding. -/
structure Signal where
  b : Bool
  s : ℝ
  u : ℝ
  v : ℝ
  hu : |u| ≤ 1
  hv : |v| ≤ 1

/-- A change of orientation exchanges the two coordinate channels. -/
def first (a : Signal) := if a.b then a.s else -a.s
def second (a : Signal) := if a.b then a.s*a.u else a.s*a.v
def third (a : Signal) := if a.b then a.s*a.v else a.s*a.u

def distance (a z : Signal) : ℝ :=
  max |first a-first z| (max |second a-second z| |third a-third z|)

theorem ratioGap {C R X Y n : ℝ} (hC : 1 ≤ C) (_hn : 3 ≤ n)
    (hR : 1/C ≤ R) (hXY : 1/n^2 ≤ |X-Y|) :
    1/(C*n^2) ≤ |X*R-Y*R| := by
  have hc : 0 < C := by linarith
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [←sub_mul,abs_mul,abs_of_pos hr,show 1/(C*n^2) = 1/n^2 * (1/C) by ring]
  exact mul_le_mul hXY hR (by positivity) (abs_nonneg _)

private lemma gainRatio {s s' x x' d : ℝ} (hs : 0 ≤ s)
    (hx' : |x'| ≤ 1) (hg : |s-s'| ≤ d) (hc : |s*x-s'*x'| ≤ d) :
    s * |x-x'| ≤ 2*d := by
  rw [← abs_of_nonneg hs, ← abs_mul]
  rw [show s*(x-x')=(s*x-s'*x')+(s'-s)*x' by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm s' s]
  linarith only [hc,hg,mul_le_of_le_one_right (abs_nonneg (s-s')) hx']

/-- For distinct locations it is enough that equal orientations force
one of the stated ratio gaps. The inputs do not require equal gains. -/
theorem separation {n t C : ℝ} (hn : 3 ≤ n) (ht : 0 < t) (hC : 1 ≤ C)
    (a z : Signal) (hs : t/n^3 ≤ a.s) (hz : t/n^3 ≤ z.s)
    (hgap : a.b = z.b → 1/(C*n) ≤ |a.u-z.u| ∨ 1/(C*n^2) ≤ |a.v-z.v|) :
    t/(2*C*n^5) ≤ distance a z := by
  have hn0 : 0 < n := by linarith
  have hc : 0 < C := by linarith
  have ha : 0 < a.s := lt_of_lt_of_le (by positivity) hs
  have hb : 0 < z.s := lt_of_lt_of_le (by positivity) hz
  have h1 : |first a-first z| ≤ distance a z := le_max_left _ _
  have h2 : |second a-second z| ≤ distance a z :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : |third a-third z| ≤ distance a z :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases he : a.b = z.b
  · have h4 : |a.s-z.s| ≤ distance a z ∧
        |a.s*a.u-z.s*z.u| ≤ distance a z ∧ |a.s*a.v-z.s*z.v| ≤ distance a z := by
      cases h : z.b <;> simp only [first,second,third,he,h,Bool.false_eq_true,if_false,if_true,
        neg_sub_neg,abs_sub_comm z.s a.s] at h1 h2 h3
      · exact ⟨h1,h3,h2⟩
      · exact ⟨h1,h2,h3⟩
    have aux (x y : ℝ) (hy : |y| ≤ 1) (hd : |a.s*x-z.s*y| ≤ distance a z)
        (hxy : 1/(C*n^2) ≤ |x-y|) : t/(2*C*n^5) ≤ distance a z := by
      have h := (mul_le_mul hs hxy (by positivity) ha.le).trans
        (gainRatio ha.le hy h4.1 hd)
      rw [show t/n^3*(1/(C*n^2)) = 2*(t/(2*C*n^5)) by ring] at h
      linarith only [h]
    rcases hgap he with hu | hv
    · apply aux a.u z.u z.hu h4.2.1
      apply le_trans _ hu
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
    · exact aux a.v z.v z.hv h4.2.2 hv
  · have h4 : |first a-first z| = a.s + z.s := by
      cases h : a.b <;> cases h' : z.b <;>
        simp [first,h,h'] at he ⊢
      · rw [show -a.s-z.s = -(a.s+z.s) by ring,abs_neg,abs_of_pos (by positivity)]
      · positivity
    apply le_trans _ h1
    rw [h4]
    apply le_trans _ (le_add_of_nonneg_right hb.le)
    apply le_trans _ hs
    apply div_le_div_of_nonneg_left ht.le (by positivity)
    rw [show 2*C*n^5 = n^3 * (2*C*n^2) by ring]
    apply le_mul_of_one_le_right (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg n),show 9 ≤ n^2 by nlinarith]

open Real

private theorem grid_sine {n x : ℝ} (hn : 3 ≤ n) (hl : 1 ≤ x) (hu : x ≤ 2*n-1) :
    1/n ≤ sin (π*x/(2*n)) := by
  have hn0 : 0 < n := by linarith
  have aux (y : ℝ) (h : 1 ≤ y) (h' : y ≤ n) :
      1/n ≤ sin (π*y/(2*n)) := by
    rw [show π*y/(2*n) = π/2*(y/n) by ring]
    exact (div_le_div_of_nonneg_right h hn0.le).trans
      (le_sin_mul (div_nonneg (by linarith) hn0.le) ((div_le_one hn0).mpr h'))
  by_cases h : x ≤ n
  · exact aux x hl h
  · rw [←sin_pi_sub,show π - π*x/(2*n) = π*(2*n-x)/(2*n) by field_simp; ring]
    exact aux (2*n-x) (by linarith) (by linarith)

/-- The inequality includes both integer and half-integer grids, and
even applies to any two real sites at least one lattice step apart. -/
theorem cosineGap {n x y : ℝ} (hn : 3 ≤ n)
    (hx : 0 ≤ x) (hx' : x ≤ n) (hy : 0 ≤ y) (hy' : y ≤ n)
    (hxy : 1 ≤ |x-y|) :
    2/n^2 ≤ |cos (π*x/n)-cos (π*y/n)| := by
  have hn0 : 0 < n := by linarith
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ n) (hd : 1 ≤ b-a) :
      2/n^2 ≤ |cos (π*a/n)-cos (π*b/n)| := by
    have hp := grid_sine (x:=a+b) hn (by linarith) (by linarith)
    have hq := grid_sine (x:=b-a) hn hd (by linarith)
    have hp0 : 0 < sin (π*(a+b)/(2*n)) := lt_of_lt_of_le (by positivity) hp
    have hq0 : 0 < sin (π*(b-a)/(2*n)) := lt_of_lt_of_le (by positivity) hq
    rw [cos_sub_cos, show (π*a/n+π*b/n)/2=π*(a+b)/(2*n) by ring,
      show (π*a/n-π*b/n)/2= -(π*(b-a)/(2*n)) by ring,sin_neg,
      show -2*sin (π*(a+b)/(2*n)) * -sin (π*(b-a)/(2*n)) =
        2*(sin (π*(a+b)/(2*n))*sin (π*(b-a)/(2*n))) by ring,
      abs_of_pos (by positivity),show 2/n^2 = 2*((1/n)*(1/n)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp hq (by positivity) hp0.le) (by norm_num)
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hxy
    exact aux x y hx hy' hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hxy
    rw [abs_sub_comm]
    exact aux y x hy hx' hxy

theorem scaledCosineGap {n x y C R : ℝ} (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hx : 0 ≤ x) (hx' : x ≤ n) (hy : 0 ≤ y) (hy' : y ≤ n)
    (hxy : 1 ≤ |x-y|) (hr : 1/C ≤ R) :
    1/(C*n^2) ≤ |cos (π*x/n)*R-cos (π*y/n)*R| := by
  exact ratioGap hC hn hr ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
    (sq_nonneg n)).trans (cosineGap hn hx hx' hy hy' hxy))

/-- Convert unscaled ratios to negative readout channels at 1/32 weight. -/
def attenuate (a : Signal) : Signal where
  b := a.b
  s := a.s
  u := -a.u/32
  v := -a.v/32
  hu := by rw [abs_div,abs_neg]; norm_num; linarith [a.hu]
  hv := by rw [abs_div,abs_neg]; norm_num; linarith [a.hv]

theorem concrete {n t : ℝ} (hn : 3 ≤ n) (ht : 0 < t)
    (a z : Signal) (hs : t/(12*n^3) ≤ a.s) (hz : t/(12*n^3) ≤ z.s)
    (hgap : a.b = z.b → 1/(32*n) ≤ |a.u-z.u| ∨ 1/(32*n^2) ≤ |a.v-z.v|) :
    t/(24576*n^5) ≤ distance (attenuate a) (attenuate z) := by
  rw [show t/(24576*n^5)=(t/12)/(2*1024*n^5) by ring]
  apply separation hn (by positivity) (by norm_num)
  · simpa only [attenuate,show t/12/n^3=t/(12*n^3) by ring] using hs
  · simpa only [attenuate,show t/12/n^3=t/(12*n^3) by ring] using hz
  · intro he
    have aux (x y r : ℝ) (h : 1/(32*r) ≤ |x-y|) :
        1/(1024*r) ≤ |-x/32 - -y/32| := by
      rw [show -x/32 - -y/32 = -(x-y)/32 by ring,abs_div,abs_neg,
        abs_of_pos (by norm_num : (0:ℝ)<32),show 1/(1024*r)=1/(32*r)/32 by ring]
      exact div_le_div_of_nonneg_right h (by norm_num)
    exact (hgap he).imp (aux _ _ _) (aux _ _ _)

#print axioms concrete
#print axioms separation
#print axioms ratioGap
#print axioms cosineGap
#print axioms scaledCosineGap
end
end Grid.Mode

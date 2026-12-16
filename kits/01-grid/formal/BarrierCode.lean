import Grid
import Mathlib.Data.Real.Sqrt

/-!
# Decoding the barrier fields

This file starts from the explicit real formulas for three outputs.
It bounds the two end corrections, proves the coordinate estimates,
and obtains a uniform separation with independent positive gains.
-/
namespace Grid.Barrier
noncomputable section
set_option maxHeartbeats 1600000

def Z (q : ℝ) (n : ℕ) := q^(2*n)
def S (q : ℝ) (n r : ℕ) :=
  (q^(2*r)-Z q n*q^(2*(n-r)))/(1-(Z q n)^2)
def T (q : ℝ) (n r : ℕ) :=
  (q^(2*(n-r))-Z q n*q^(2*r))/(1-(Z q n)^2)
def M (q : ℝ) (n r : ℕ) := 1-S q n r-T q n r
def B (q : ℝ) (n r : ℕ) := (r:ℝ)/n-T q n r
def C (q : ℝ) (n r y : ℕ) := ((y:ℝ)/n)*M q n r

theorem root_bound : 0 < 3 - Real.sqrt 8 ∧ 3 - Real.sqrt 8 ≤ 1/5 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have h' := Real.sqrt_nonneg 8
  constructor <;> nlinarith

variable {n r y r' y' : ℕ} {q : ℝ}

private lemma decay (hq : 0 < q) (hq' : q ≤ 1/5) {j : ℕ} (hj : 1 ≤ j) :
    (j:ℝ)*q^(2*j) ≤ 1/25 := by
  have hq2 : q^2 ≤ 1/25 :=
    (pow_le_pow_left₀ hq.le hq' 2).trans (by norm_num)
  induction j, hj using Nat.le_induction with
  | base => simpa using hq2
  | succ j hj ih =>
    rw [show 2*(j+1)=2*j+2 by omega,pow_add]
    push_cast
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    have haux : ((j:ℝ)+1)*q^2 ≤ j := by
      linarith only [hj',mul_le_mul_of_nonneg_left hq2 (show 0 ≤ (j:ℝ)+1 by positivity)]
    rw [mul_comm (q^(2*j)), ←mul_assoc]
    exact (mul_le_mul_of_nonneg_right haux (by positivity)).trans ih

private lemma end_bound {x w z : ℝ} (hx : 0 < x) (hx' : x ≤ 1/25)
    (hw : 0 < w) (hw' : w ≤ 1/25) (hz : z=x*w) :
    0 ≤ (x-z*w)/(1-z^2) ∧ (x-z*w)/(1-z^2) ≤ x := by
  have hz0 : 0 < z := hz.symm ▸ mul_pos hx hw
  have hzw : z ≤ w := hz.trans_le (mul_le_of_le_one_left hw.le (by linarith))
  have hp : 0 < 1-z^2 := by nlinarith
  have hh : 0 ≤ 1-w^2 := by nlinarith
  rw [show x-z*w=x*(1-w^2) by rw [hz];ring]
  refine ⟨div_nonneg (mul_nonneg hx.le hh) hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hz0.le hzw 2) 1) hx.le

theorem corrections (hq : 0 < q) (hq' : q ≤ 1/5) (hr : 1 ≤ r) (hr' : r < n) :
    0 ≤ S q n r ∧ S q n r ≤ 1/25 ∧ 0 ≤ T q n r ∧ T q n r ≤ 1/25 ∧
    (r:ℝ)*S q n r ≤ 1/25 ∧ ((n:ℝ)-r)*T q n r ≤ 1/25 := by
  have h (i : ℕ) (hi : 1 ≤ i) : q^(2*i) ≤ 1/25 := by
    apply le_trans _ (decay hq hq' hi)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hi)
  have hw : 1 ≤ n-r := by omega
  have hz : Z q n=q^(2*r)*q^(2*(n-r)) := by
    rw [Z,←pow_add,show 2*r+2*(n-r)=2*n by omega]
  have ha := end_bound (by positivity) (h _ hr) (by positivity) (h _ hw) hz
  have hb := end_bound (by positivity) (h _ hw) (by positivity) (h _ hr)
    (hz.trans (mul_comm _ _))
  refine ⟨ha.1,ha.2.trans (h _ hr),hb.1,hb.2.trans (h _ hw),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg r)).trans (decay hq hq' hr)
  · rw [← Nat.cast_sub hr'.le]
    exact (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)).trans (decay hq hq' hw)

/-- One coordinate is exact and the other is within a quarter of
    its integer label. The scale exceeds 23/25 throughout the mesh. -/
theorem ratios (hn : 4 ≤ n) (hq : 0 < q) (hq' : q ≤ 1/5)
    (hr : 1 ≤ r) (hr' : r < n) (y : ℕ) :
    1/2 ≤ M q n r ∧ 23/25 ≤ M q n r ∧
    |(n:ℝ)*B q n r/M q n r-r| ≤ 1/4 ∧
    (n:ℝ)*C q n r y/M q n r = y := by
  obtain ⟨ha,ha',hb,hb',hc,hd⟩ := corrections hq hq' hr hr'
  have hm : 23/25 ≤ M q n r := by unfold M; linarith only [ha',hb']
  have hm0 : 0 < M q n r := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨by linarith, hm, ?_, ?_⟩
  · have hi : (n:ℝ)*B q n r - M q n r*r =
        (r:ℝ)*S q n r - ((n:ℝ)-r)*T q n r := by
      rw [B,M,mul_sub,mul_div_cancel₀ _ hn0.ne']
      ring
    rw [div_sub' hm0.ne', hi, abs_div,abs_of_pos hm0,div_le_iff₀ hm0,abs_le]
    have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) ha
    have h2 := mul_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ n by exact_mod_cast hr'.le)) hb
    constructor <;> linarith only [hc,hd,h1,h2,hm]
  · unfold C
    field_simp

def channel (n : ℕ) (g x : ℝ) := g*x / (512*(n:ℝ)^2)
def discrepancy (q : ℝ) (n r y r' y' : ℕ) (g g' : ℝ) : ℝ :=
  max |channel n g (M q n r) - channel n g' (M q n r')|
    (max |channel n g (B q n r) - channel n g' (B q n r')|
      |channel n g (C q n r y) - channel n g' (C q n r' y')|)

private lemma unscale {N a b t : ℝ} (hN : 0 < N)
    (h : |a/(512*N^2) - b/(512*N^2)| < t/(4096*N^3)) :
    8*N*|a-b| < t := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 512*N^2),
    div_lt_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 512*N^2 by positivity)
  linarith only [h]

private lemma recover {N s s' x x' t : ℝ} {i i' : ℕ}
    (hN : 0 < N) (ht : 0 < t) (hs : t/2 ≤ s)
    (hi : (i':ℝ)+1 ≤ N)
    (hx : |N*x-i| ≤ 1/4) (hx' : |N*x'-i'| ≤ 1/4)
    (h0 : 8*N*|s-s'| < t) (h1 : 8*N*|s*x-s'*x'| < t) : i = i' := by
  have hp : 0 < s := by linarith
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hx₃,hx₄⟩ := abs_le.mp hx'
  have hb : |x'| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_left _ hN <;>
      linarith [Nat.cast_nonneg (α:=ℝ) i']
  have h2 : s*|x-x'| ≤ |s*x-s'*x'| + |s-s'| := by
    rw [show s*|x-x'| = |s*(x-x')| by rw [abs_mul,abs_of_pos hp]]
    rw [show s*(x-x')=(s*x-s'*x')+(s'-s)*x' by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_sub_comm s' s]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hb)
  by_cases hne : i=i'
  · exact hne
  exfalso
  have hlow : 1/2 ≤ N*|x-x'| := by
    rw [←abs_of_pos hN,←abs_mul]
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hlt : (i:ℝ)+1 ≤ i' := by exact_mod_cast (show i+1 ≤ i' by omega)
      linarith only [hx₂,hx₃,hlt,neg_le_abs (N*(x-x'))]
    · have hlt : (i':ℝ)+1 ≤ i := by exact_mod_cast (show i'+1 ≤ i by omega)
      linarith only [hx₁,hx₄,hlt,le_abs_self (N*(x-x'))]
  linarith only [h0,h1,hs,mul_le_mul_of_nonneg_left hlow hp.le,
    mul_le_mul_of_nonneg_left h2 hN.le]

theorem separation (hn : 4 ≤ n) (hq : 0 < q) (hq' : q ≤ 1/5)
    (hr : 1 ≤ r) (hr1 : r < n) (hy : y < n)
    (hr' : 1 ≤ r') (hr1' : r' < n) (hy' : y' < n)
    (hne : (r,y) ≠ (r',y')) {t g g' : ℝ} (ht : 0 < t) (hg : t ≤ g) (_hg' : t ≤ g') :
    t/(4096*(n:ℝ)^3) ≤ discrepancy q n r y r' y' g g' := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hm,_,hb,hc⟩ := ratios hn hq hq' hr hr1 y
  obtain ⟨hm',_,hb',hc'⟩ := ratios hn hq hq' hr' hr1' y'
  have hp : 0 < M q n r := by linarith
  have hp' : 0 < M q n r' := by linarith
  have hs : t/2 ≤ g*M q n r := by
    linarith only [mul_le_mul hg hm (by norm_num) (ht.le.trans hg)]
  by_contra! h
  rw [discrepancy,max_lt_iff,max_lt_iff] at h
  have h0 := unscale hn0 h.1
  have aux (i j : ℕ) (x z : ℝ) (_hi : i < n) (hj : j < n)
      (hx : |(n:ℝ)*x/M q n r-i| ≤ 1/4)
      (hz : |(n:ℝ)*z/M q n r'-j| ≤ 1/4)
      (hd : |channel n g x-channel n g' z| < t/(4096*(n:ℝ)^3)) : i=j := by
    apply recover (x:=x/M q n r) (x':=z/M q n r') hn0 ht hs
      (by exact_mod_cast hj) _ _ h0
    · rw [show g*M q n r*(x/M q n r)=g*x by field_simp; ring,
          show g'*M q n r'*(z/M q n r')=g'*z by field_simp; ring]
      exact unscale hn0 hd
    · rwa [← mul_div_assoc]
    · rwa [← mul_div_assoc]
  have h1 := aux r r' _ _ hr1 hr1' hb hb' h.2.1
  have h2 := aux y y' (C q n r y) (C q n r' y') hy hy'
    (by rw [hc]; norm_num) (by rw [hc']; norm_num) h.2.2
  exact hne (Prod.ext h1 h2)

theorem requested_gap (hn : 4 ≤ n) (hq : 0 < q) (hq' : q ≤ 1/5)
    (hr : 1 ≤ r) (hr1 : r < n) (hy : y < n)
    (hr' : 1 ≤ r') (hr1' : r' < n) (hy' : y' < n)
    (hne : (r,y) ≠ (r',y')) {t g g' : ℝ} (ht : 0 < t) (hg : t ≤ g) (hg' : t ≤ g') :
    t/(8192*(n:ℝ)^3) ≤ discrepancy q n r y r' y' g g' := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply le_trans _ (separation hn hq hq' hr hr1 hy hr' hr1' hy' hne ht hg hg')
  exact div_le_div_of_nonneg_left ht.le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))


private lemma perturbed_ratio {N a b s x δ : ℝ} {i : ℕ}
    (hN : 0 < N) (hi : (i:ℝ)+1 ≤ N) (ha : 0 < a) (hδ : 8*N*δ < a)
    (hx : |N*x-i| ≤ 1/4) (h0 : |a-s| ≤ δ) (h1 : |b-s*x| ≤ δ) :
    |N*b/a-i| < 1/2 := by
  have hb : |x| ≤ 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_left _ hN <;>
      linarith [Nat.cast_nonneg (α:=ℝ) i]
  have h2 : |b-a*x| ≤ δ+δ := by
    rw [show b-a*x = (b-s*x)+(s-a)*x by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_sub_comm s a]
    exact add_le_add h1 ((mul_le_of_le_one_right (abs_nonneg _) hb).trans h0)
  have h3 : |N*b/a-N*x| < 1/4 := by
    rw [div_sub' ha.ne',show N*b-a*(N*x)=N*(b-a*x) by ring,
      abs_div,abs_mul,abs_of_pos ha,abs_of_pos hN,div_lt_iff₀ ha]
    linarith only [hδ,mul_le_mul_of_nonneg_left h2 hN.le]
  linarith only [h3,hx,abs_sub_le (N*b/a) (N*x) (i:ℝ)]

/-- Direct integer recovery by rounding the ratios, even at the closed
    noise radius t/(8192 n³). The decoder needs no estimate of the gain. -/
theorem noisy_decode (hn : 4 ≤ n) (hq : 0 < q) (hq' : q ≤ 1/5)
    (hr : 1 ≤ r) (hr1 : r < n) (hy : y < n)
    {t g a b c : ℝ} (ht : 0 < t) (hg : t ≤ g)
    (ha : |a - channel n g (M q n r)| ≤ t/(8192*(n:ℝ)^3))
    (hb : |b - channel n g (B q n r)| ≤ t/(8192*(n:ℝ)^3))
    (hc : |c - channel n g (C q n r y)| ≤ t/(8192*(n:ℝ)^3)) :
    0 < a ∧ |(n:ℝ)*b/a-r| < 1/2 ∧ |(n:ℝ)*c/a-y| < 1/2 := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  obtain ⟨_,hm,hx,hz⟩ := ratios hn hq hq' hr hr1 y
  have hm0 : 0 < M q n r := by linarith
  let δ := t/(8192*(n:ℝ)^3)
  have hδ0 : 0 < δ := by unfold δ; positivity
  have hs : 12*(n:ℝ)*δ ≤ channel n g (M q n r) := by
    rw [show 12*(n:ℝ)*δ=(t*(3/4))/(512*(n:ℝ)^2) by unfold δ; field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul hg (by linarith) (by norm_num) (ht.le.trans hg)
  have hδ : 8*(n:ℝ)*δ < a := by
    have h0 : -(δ) ≤ a-channel n g (M q n r) := (abs_le.mp ha).1
    linarith only [h0,hs,hδ0,le_mul_of_one_le_left hδ0.le hn1]
  have hp : 0 < a := lt_trans (by positivity) hδ
  have aux (i : ℕ) (u x : ℝ) (hi : i < n)
      (h1 : |(n:ℝ)*x/M q n r-i| ≤ 1/4)
      (h2 : |u-channel n g x| ≤ δ) : |(n:ℝ)*u/a-i| < 1/2 := by
    apply perturbed_ratio (x:=x/M q n r) hn0 (by exact_mod_cast hi) hp hδ _ ha
    · rw [show channel n g (M q n r)*(x/M q n r)=channel n g x by
            unfold channel; field_simp; ring]
      exact h2
    · rwa [← mul_div_assoc]
  exact ⟨hp,aux r b _ hr1 hx hb,aux y c (C q n r y) hy (by rw [hz]; norm_num) hc⟩

#print axioms noisy_decode
#print axioms root_bound
#print axioms corrections
#print axioms ratios
#print axioms separation
#print axioms requested_gap
end
end Grid.Barrier

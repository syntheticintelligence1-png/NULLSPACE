import Grid

/-!
# Green function of the reflecting path, one positive spectral mode

Use r = exp(-μ), so r t² = (1-r)². No transcendental functions are
needed here. The inverse column is proved by recurrence including
both endpoints. The two-column estimates use r^D ≤ Q (in the paper
Q = q^p), r^n ≤ 1/5, and separation in columns. Trigonometric mode
decomposition and the choice of the decay ratio are analytic inputs.
-/
namespace Blind
noncomputable section
set_option maxHeartbeats 1800000

def orb (r : ℝ) (n a : ℕ) := r^a + r^(2*n-a)
def pathDen (r : ℝ) (n : ℕ) := (1-r^2)*(1-r^(2*n))
def kernel (r : ℝ) (n i j : ℕ) :=
  orb r n (i-j+(j-i)) + orb r n (i+j+1)
def green (r : ℝ) (n i j : ℕ) := r * kernel r n i j / pathDen r n

variable {n i j D : ℕ} {r t Q : ℝ}

lemma pathDen_pos (hn : 0 < n) (hr : 0 < r) (hu : r < 1) :
    0 < pathDen r n :=
  mul_pos (sub_pos.mpr (pow_lt_one₀ hr.le hu (by norm_num)))
    (sub_pos.mpr (pow_lt_one₀ hr.le hu (by omega)))

lemma orb_reflect (r : ℝ) {a : ℕ} (ha : a ≤ 2*n) :
    orb r n (2*n-a) = orb r n a := by
  unfold orb
  rw [show 2*n - (2*n - a) = a by omega, add_comm]

lemma kernel_reflect (r : ℝ) (hi : i < n) (hj : j < n) :
    kernel r n (n-1-i) (n-1-j) = kernel r n i j := by
  unfold kernel
  rw [show n-1-i-(n-1-j)+(n-1-j-(n-1-i)) = i-j+(j-i) by omega,
      show n-1-i+(n-1-j)+1 = 2*n-(i+j+1) by omega, orb_reflect _ (by omega)]

lemma green_reflect (r : ℝ) (hi : i < n) (hj : j < n) :
    green r n (n-1-i) (n-1-j) = green r n i j := by
  unfold green
  rw [kernel_reflect r hi hj]

lemma orb_hom (r : ℝ) {a : ℕ} (ha : 0 < a) (hb : a < 2*n) :
    (1+r^2)*orb r n a - r*(orb r n (a-1)+orb r n (a+1)) = 0 := by
  have l : r^a = r^(a-1)*r := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have h : r^(2*n-a) = r^(2*n-(a+1))*r := by
    rw [← pow_succ, show 2*n-(a+1)+1 = 2*n-a by omega]
  unfold orb
  rw [show 2*n-(a-1) = 2*n-a+1 by omega, pow_succ r (2*n-a), pow_succ r a, l, h]
  ring

lemma orb_jump (r : ℝ) (hn : 0 < n) :
    (1+r^2)*orb r n 0 - r*(orb r n 1 + orb r n 1) = pathDen r n := by
  unfold orb pathDen
  rw [Nat.sub_zero, pow_zero, pow_one, show r^(2*n) = r^(2*n-1)*r by
      rw [← pow_succ, show 2*n-1+1 = 2*n by omega]]
  ring

lemma left_end (r : ℝ) (hn : 1 < n) (hj : j < n) :
    (1+r^2)*kernel r n 0 j - r*(kernel r n 0 j + kernel r n 1 j)
    = if 0 = j then pathDen r n else 0 := by
  have h := orb_hom (n:=n) (a:=j+1) r (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h
  unfold kernel
  simp only [Nat.zero_sub, Nat.sub_zero, zero_add]
  by_cases h0 : 0 = j
  · subst j
    simp only [Nat.zero_sub, Nat.sub_zero, zero_add, add_zero, if_true]
    norm_num at h
    norm_num
    linarith only [h, orb_jump r (by omega : 0 < n)]
  · rw [if_neg h0, show 1-j+(j-1) = j-1 by omega, show 1+j+1 = j+1+1 by omega]
    linarith only [h, orb_hom (n:=n) (a:=j) r (by omega) (by omega)]

lemma interior (r : ℝ) (hi : 0 < i) (hi' : i+1 < n) (hj : j < n) :
    (1+r^2)*kernel r n i j - r*(kernel r n (i-1) j + kernel r n (i+1) j)
    = if i = j then pathDen r n else 0 := by
  have h := orb_hom (n:=n) (a:=i+j+1) r (by omega) (by omega)
  unfold kernel
  rw [show i-1+j+1 = i+j+1-1 by omega, show i+1+j+1 = i+j+1+1 by omega]
  rcases lt_trichotomy i j with h₀ | h₀ | h₀
  · rw [if_neg h₀.ne, show i-j+(j-i) = j-i by omega,
        show i-1-j+(j-(i-1)) = j-i+1 by omega,
        show i+1-j+(j-(i+1)) = j-i-1 by omega]
    linarith only [h, orb_hom (n:=n) (a:=j-i) r (by omega) (by omega)]
  · rw [if_pos h₀, show i-j+(j-i) = 0 by omega,
        show i-1-j+(j-(i-1)) = 1 by omega,
        show i+1-j+(j-(i+1)) = 1 by omega]
    linarith only [h, orb_jump r (by omega : 0 < n)]
  · rw [if_neg h₀.ne', show i-j+(j-i) = i-j by omega,
        show i-1-j+(j-(i-1)) = i-j-1 by omega,
        show i+1-j+(j-(i+1)) = i-j+1 by omega]
    linarith only [h, orb_hom (n:=n) (a:=i-j) r (by omega) (by omega)]

lemma path_kernel (r : ℝ) (hn : 1 < n) (hi : i < n) (hj : j < n) :
    (1+r^2)*kernel r n i j -
    r*(kernel r n (i-1) j + kernel r n (min (i+1) (n-1)) j)
    = if i = j then pathDen r n else 0 := by
  by_cases h0 : i = 0
  · subst i
    rw [show min (0+1) (n-1) = 1 by omega]
    exact left_end r hn hj
  by_cases h1 : i + 1 < n
  · rw [min_eq_left (by omega)]
    exact interior r (by omega) h1 hj
  have H := left_end (j:=n-1-j) r hn (by omega)
  rw [← kernel_reflect r (show 0 < n by omega) (show n-1-j < n by omega),
      ← kernel_reflect r (show 1 < n by omega) (show n-1-j < n by omega),
      show n-1-0 = i by omega, show n-1-(n-1-j) = j by omega,
      show n-1-1 = i-1 by omega] at H
  simp only [show 0 = n-1-j ↔ i=j by omega] at H
  rw [show min (i+1) (n-1) = i by omega, add_comm (kernel _ _ _ _) (kernel _ _ _ _)]
  exact H

/-- Each Green column solves (P + t² I)G = δ for the reflecting path.
The two virtual boundary neighbors duplicate the respective endpoints. -/
theorem path_resolvent (hn : 1 < n) (hi : i < n) (hj : j < n)
    (hr : 0 < r) (hu : r < 1) (ht : r*t^2 = (1-r)^2) :
    (2+t^2)*green r n i j - green r n (i-1) j - green r n (min (i+1) (n-1)) j
    = if i = j then 1 else 0 := by
  have hd := pathDen_pos (by omega : 0 < n) hr hu
  have hc : (2+t^2)*r = 1+r^2 := by linarith only [ht]
  have hk := path_kernel r hn hi hj
  unfold green
  rw [← mul_div_assoc, ← mul_assoc, hc, ← sub_div, ← sub_div,
     show ∀ a b c : ℝ, a - r*b - r*c = a-r*(b+c) by intros; ring,
     hk]
  split
  · exact div_self hd.ne'
  · exact zero_div _

lemma orb_le {a : ℕ} (hr : 0 < r) (hu : r < 1) (hd : 2*D ≤ n)
    (ha : D ≤ a) (hb : a+D ≤ 2*n) :
    orb r n a ≤ r^D * (1 + r^n) := by
  have aux := mul_nonneg (sub_nonneg.mpr
      (pow_le_one₀ hr.le hu.le (n:=a-D))) (sub_nonneg.mpr
      (pow_le_one₀ hr.le hu.le (n:=2*n-a-D)))
  have hh : r^(a-D) * r^(2*n-a-D) ≤ r^n := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hu.le (by omega)
  have h₀ : r^a = r^D * r^(a-D) := by rw [← pow_add]; congr 1; omega
  have h₁ : r^(2*n-a) = r^D * r^(2*n-a-D) := by rw [← pow_add]; congr 1; omega
  rw [orb, h₀, h₁, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh,aux]) (pow_nonneg hr.le D)

lemma spectral_factor (hr : 0 < r) (hu : r < 1) (ht : 0 ≤ t)
    (htr : r*t^2 = (1-r)^2) : 2*r*t ≤ 1-r^2 := by
  have h₂ := pow_le_one₀ hr.le hu.le (n:=2)
  apply (sq_le_sq₀ (by positivity) (sub_nonneg.mpr h₂)).mp
  linarith only [congrArg (fun v => r*v) htr, sq_nonneg ((1-r)^2)]

/-- Bound on the value of a separated resolvent column. -/
theorem green_le (hr : 0 < r) (hu : r < 1) (ht : 0 ≤ t)
    (htr : r*t^2 = (1-r)^2) (hn : 0 < n) (hd : 2*D ≤ n)
    (hw : r^n ≤ 1/5) (hQ : r^D ≤ Q) (hi : i < n) (hj : j < n)
    (hsep : j+D ≤ i ∨ i+D ≤ j) :
    |t * green r n i j| ≤ (5/4) * Q := by
  have hk : kernel r n i j ≤ 2*(r^D * (1+r^n)) := by
    rw [kernel,two_mul]
    exact add_le_add (orb_le hr hu hd (by omega) (by omega))
      (orb_le hr hu hd (by omega) (by omega))
  have hs := spectral_factor hr hu ht htr
  have hp := pathDen_pos hn hr hu
  have hk0 : 0 ≤ kernel r n i j := by unfold kernel orb; positivity
  have h₂ := pow_le_one₀ hr.le hu.le (n:=2)
  have hw' : 1+r^n ≤ 5/4 * (1-r^(2*n)) := by
    rw [Nat.mul_comm 2 n,pow_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hw
      (show 0 ≤ 1+r^n by positivity)]
  rw [green, abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_iff₀ hp]
  calc
    _ = (t*r)*kernel r n i j := by ring
    _ ≤ (t*r)*(2*(r^D*(1+r^n))) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (2*r*t)*(r^D*(1+r^n)) := by ring
    _ ≤ (1-r^2)*(Q*(5/4*(1-r^(2*n)))) := by
      have hq := (pow_nonneg hr.le D).trans hQ
      exact mul_le_mul hs
        (mul_le_mul hQ hw' (by positivity) hq) (by positivity) (sub_nonneg.mpr h₂)
    _ = _ := by unfold pathDen; ring

lemma kernel_step (r : ℝ) (hs : i+1 ≤ j) (hj : j < n) :
    kernel r n (i+1) j - kernel r n i j =
    (1-r)*(r^(j-i-1)+r^(2*n-i-j-2))*(1-r^(2*i+2)) := by
  have h₀ : r^(j-i) = r^(j-i-1)*r := by rw [← pow_succ]; congr 1; omega
  have h₁ : r^(2*n-(j-i)) = r^(2*n-i-j-2)*r^(2*i+2) := by
    rw [← pow_add]; congr 1; omega
  have h₂ : r^(2*n-(j-i-1)) = r^(2*n-i-j-2)*r^(2*i+2)*r := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have h₃ : r^(i+j+1) = r^(j-i-1)*r^(2*i+2) := by
    rw [← pow_add]; congr 1; omega
  have h₄ : r^(i+1+j+1) = r^(j-i-1)*r^(2*i+2)*r := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have h₅ : r^(2*n-(i+j+1)) = r^(2*n-i-j-2)*r := by
    rw [← pow_succ]; congr 1; omega
  unfold kernel orb
  rw [show i+1-j+(j-(i+1)) = j-i-1 by omega, show i-j+(j-i) = j-i by omega,
      show 2*n-(i+1+j+1) = 2*n-i-j-2 by omega,h₀,h₁,h₂,h₃,h₄,h₅]
  ring

lemma green_step (hr : 0 < r) (hu : r < 1) (hQ : r^D ≤ Q)
    (hj : j < n) (hsep : i+1+D ≤ j) :
    |green r n i j - green r n (i+1) j| ≤ Q := by
  have hd := pathDen_pos (by omega : 0 < n) hr hu
  have h₀ := sub_nonneg.mpr (pow_le_one₀ hr.le hu.le (n:=2*i+2))
  have h₁ : 1-r^(2*i+2) ≤ 1-r^(2*n) :=
    sub_le_sub_left (pow_le_pow_of_le_one hr.le hu.le (by omega)) 1
  have h₂ : r^(j-i-1)+r^(2*n-i-j-2) ≤ Q+Q :=
    add_le_add ((pow_le_pow_of_le_one hr.le hu.le (by omega)).trans hQ)
      ((pow_le_pow_of_le_one hr.le hu.le (by omega)).trans hQ)
  have h₃ : r*(1-r)*2 ≤ 1-r^2 := by nlinarith [sq_nonneg (1-r)]
  have h₄ : 0 < 1-r := sub_pos.mpr hu
  have h₅ : 0 ≤ Q := (pow_nonneg hr.le D).trans hQ
  rw [abs_sub_comm,green,green,←sub_div,←mul_sub,kernel_step r (by omega) hj,
      abs_of_nonneg (by positivity), div_le_iff₀ hd]
  calc
    _ = (r*(1-r)*(r^(j-i-1)+r^(2*n-i-j-2)))*(1-r^(2*i+2)) := by ring
    _ ≤ ((1-r^2)*Q)*(1-r^(2*n)) := by
      apply mul_le_mul _ h₁ h₀ (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)) h₅)
      calc
        _ ≤ r*(1-r)*(Q+Q) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = r*(1-r)*2*Q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ h₅
    _ = _ := by unfold pathDen; ring

/-- Bound on the first difference across two empty columns. -/
theorem green_adjacent (hr : 0 < r) (hu : r < 1) (hQ : r^D ≤ Q)
    (hi : i+1 < n) (hj : j < n) (hsep : j+D ≤ i ∨ i+1+D ≤ j) :
    |green r n i j - green r n (i+1) j| ≤ Q := by
  rcases hsep with hl | hh
  · have hm := green_step (i:=n-1-(i+1)) (j:=n-1-j) hr hu hQ
      (by omega : n-1-j < n) (by omega)
    rw [show n-1-(i+1)+1 = n-1-i by omega,
      green_reflect r hi hj, green_reflect r (by omega : i < n) hj,
      abs_sub_comm] at hm
    exact hm
  · exact green_step hr hu hQ hj hh

lemma kernel_diag (r : ℝ) (hi : i+1 < n) :
    r * (kernel r n (i+1) (i+1) - kernel r n i i) =
    (1-r^2)*(r^(2*n-2*i-2)-r^(2*i+2)) := by
  have h₀ : r^(i+1+(i+1)+1) = r^(i+i+1)*r^2 := by
    rw [←pow_add]; congr 1; omega
  have h₁ : r^(2*n-(i+i+1)) = r^(2*n-(i+1+(i+1)+1))*r^2 := by
    rw [←pow_add]; congr 1; omega
  have h₂ : r^(2*n-2*i-2) = r^(2*n-(i+1+(i+1)+1))*r := by
    rw [←pow_succ]; congr 1; omega
  have h₃ : r^(2*i+2) = r^(i+i+1)*r := by
    rw [←pow_succ]; congr 1; omega
  unfold kernel orb
  rw [Nat.sub_self,Nat.sub_self,h₀,h₁,h₂,h₃]
  ring

lemma diag_aux {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : a ≤ c) :
    a-b ≤ c*(1-a*b) := by
  have hm : 0 ≤ 1-a*b := sub_nonneg.mpr ((mul_le_of_le_one_left hb ha').trans hb')
  calc
    _ ≤ a*(1-a*b) := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha' (n:=2)) hb]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hm

/-- The change of the diagonal across adjacent columns is bounded by
the square of the off-source envelope. -/
theorem green_diagonal (hr : 0 < r) (hu : r < 1) (hQ : r^D ≤ Q)
    (hl : D ≤ i) (hh : i+1+D < n) :
    |green r n i i - green r n (i+1) (i+1)| ≤ Q^2 := by
  have hd := pathDen_pos (by omega : 0 < n) hr hu
  have hs := pow_le_pow_left₀ (pow_nonneg hr.le _) hQ 2
  rw [← pow_mul] at hs
  have h₀ : r^(2*n-2*i-2) ≤ Q^2 :=
    (pow_le_pow_of_le_one hr.le hu.le (by omega)).trans hs
  have h₁ : r^(2*i+2) ≤ Q^2 :=
    (pow_le_pow_of_le_one hr.le hu.le (by omega)).trans hs
  have h₂ : |r^(2*n-2*i-2)-r^(2*i+2)| ≤ Q^2*(1-r^(2*n)) := by
    have h₃ := diag_aux (pow_nonneg hr.le _) (pow_le_one₀ hr.le hu.le)
      (pow_nonneg hr.le (2*i+2)) (pow_le_one₀ hr.le hu.le) h₀
    have h₄ := diag_aux (pow_nonneg hr.le _) (pow_le_one₀ hr.le hu.le)
      (pow_nonneg hr.le (2*n-2*i-2)) (pow_le_one₀ hr.le hu.le) h₁
    rw [←pow_add,show 2*n-2*i-2+(2*i+2)=2*n by omega] at h₃
    rw [←pow_add,show 2*i+2+(2*n-2*i-2)=2*n by omega] at h₄
    exact abs_le.mpr ⟨by linarith only [h₄],h₃⟩
  have h₅ := sub_nonneg.mpr (pow_le_one₀ hr.le hu.le (n:=2))
  rw [abs_sub_comm,green,green,←sub_div,←mul_sub,kernel_diag r (by omega),
      abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_mul,abs_of_nonneg h₅]
  unfold pathDen
  linarith only [mul_le_mul_of_nonneg_left h₂ h₅]

theorem green_estimates (hr : 0 < r) (hu : r < 1) (ht : 0 ≤ t)
    (htr : r*t^2 = (1-r)^2) (hw : r^n ≤ 1/5) (hQ : r^D ≤ Q)
    (hl : D ≤ i) (hh : i+1+D < n) (hj : j < n) (hsep : j+D ≤ i ∨ i+1+D ≤ j) :
    |t * green r n i j| ≤ (5/4)*Q ∧
    |t * green r n (i+1) j| ≤ (5/4)*Q ∧
    |green r n i j - green r n (i+1) j| ≤ Q ∧
    |green r n i i - green r n (i+1) (i+1)| ≤ Q^2 :=
  ⟨green_le hr hu ht htr (by omega) (by omega) hw hQ (by omega) hj (by omega),
   green_le hr hu ht htr (by omega) (by omega) hw hQ (by omega) hj (by omega),
   green_adjacent hr hu hQ (by omega) hj hsep, green_diagonal hr hu hQ hl hh⟩

#print axioms path_resolvent
#print axioms green_estimates
end
end Blind

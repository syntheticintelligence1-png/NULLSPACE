import Grid

namespace Grid
open Finset Edge
set_option maxHeartbeats 1500000
noncomputable section

def n (m : ℕ) : ℝ := (m:ℝ) + 1
theorem npos (m : ℕ) : 0 < n m := by unfold n; positivity
def Rim (m x y : ℕ) := x ≤ m ∧ y ≤ m ∧ (x = 0 ∨ x = m ∨ y = 0 ∨ y = m)

def Controlled (m : ℕ) (u : Field) (k : ℝ) :=
  ∀ (v : Field) (z : ℝ), 0 ≤ z → (∀ x y, Rim m x y → |v x y| ≤ z) →
  |E m u v| ≤ k*z

lemma sumBound (m : ℕ) (f : ℕ → ℝ) (k : ℝ)
    (h : ∀ i, i ≤ m → |f i| ≤ k) : |∑ i ∈ range (m+1), f i| ≤ n m * k := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range (m+1), k := sum_le_sum fun i hi => h i (by simp at hi; omega)
    _ = _ := by simp [n]

lemma sideBound {m i : ℕ} (hi : i ≤ m) {v : Field} {z : ℝ}
    (hv : ∀ x y, Rim m x y → |v x y| ≤ z) :
    |v m i - v 0 i + (v i m - v i 0)| ≤ 4*z := by
  have a := abs_le.mp (hv m i (by unfold Rim; omega))
  have b := abs_le.mp (hv 0 i (by unfold Rim; omega))
  have c := abs_le.mp (hv i m (by unfold Rim; omega))
  have d := abs_le.mp (hv i 0 (by unfold Rim; omega))
  exact abs_le.mpr (by constructor <;> linarith)

theorem controlU (m : ℕ) : Controlled m U (4*n m) := by
  intro v z _ hv
  rw [drive,show 4*n m*z = n m*(4*z) by ring]
  exact sumBound _ _ _ (fun _ hi => sideBound hi hv)

theorem controlW (m : ℕ) : Controlled m W (4*(n m)^2) := by
  intro v z hz hv
  rw [pickupW,show 4*(n m)^2*z = n m*(n m*(4*z)) by ring]
  apply sumBound
  intro i hi
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
  have h : (i:ℝ) ≤ n m := by
    unfold n; linarith [show (i:ℝ) ≤ m by exact_mod_cast hi]
  exact mul_le_mul h (sideBound hi hv) (abs_nonneg _) (npos m).le

theorem controlV (m : ℕ) : Controlled m V (4*(n m)^2) := by
  intro v z hz hv
  rw [pickupV,show 4*(n m)^2*z = n m*(4*n m*z) by ring]
  apply sumBound
  intro i hi
  have a := abs_le.mp (hv m i (by unfold Rim; omega))
  have b := abs_le.mp (hv 0 i (by unfold Rim; omega))
  have c := abs_le.mp (hv i m (by unfold Rim; omega))
  have d := abs_le.mp (hv i 0 (by unfold Rim; omega))
  have t : 0 ≤ (2*(m:ℝ)+1) := by positivity
  unfold n
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a.1 t,
    mul_le_mul_of_nonneg_left a.2 t, mul_le_mul_of_nonneg_left c.1 t,
    mul_le_mul_of_nonneg_left c.2 t,b,d]

lemma codeBound {m : ℕ} {e : Edge} (h : Good m e) :
    |(A e : ℝ)| ≤ 2*n m ∧ |(B e : ℝ)| ≤ 2*n m := by
  unfold n
  cases e <;> simp only [Good,A,B] at * <;> constructor <;> apply abs_le.mpr <;>
    constructor <;> push_cast <;> exact_mod_cast (by omega)

lemma stableDigit {a b t N : ℝ} (x y : ℤ) (hb : t ≤ b) (hN : 0 < N)
    (hx : |(x:ℝ)| ≤ 2*N) (h0 : 4*N*|a-b| < t)
    (h1 : 4*|a*(x:ℝ)-b*(y:ℝ)| < t) : x = y := by
  by_contra h
  have hi : (1:ℝ) ≤ |(x:ℝ)-y| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have ht : 0 < t := lt_of_le_of_lt (by positivity) h0
  have h2 : t ≤ |b*((x:ℝ)-y)| := by
    rw [abs_mul, abs_of_pos (ht.trans_le hb)]
    exact hb.trans (le_mul_of_one_le_right (ht.trans_le hb).le hi)
  rw [show b*((x:ℝ)-y) = (a*(x:ℝ)-b*(y:ℝ)) + (b-a)*x by ring] at h2
  have h3 := h2.trans (abs_add_le _ _)
  rw [abs_mul,abs_sub_comm b a] at h3
  linarith only [h3,h0,h1,ht,mul_le_mul_of_nonneg_left hx (abs_nonneg (a-b))]

/-- If the three raw outputs are this close, the discrete address agrees.
    The gain need only be bounded below in one scenario. -/
theorem decode {m : ℕ} {e f : Edge} {a b t : ℝ} (he : Good m e) (hb : t ≤ b)
    (h0 : 4*n m*|a-b| < t)
    (h1 : 4*|a*drop e V - b*drop f V| < t)
    (h2 : 4*|a*drop e W - b*drop f W| < t) : e = f := by
  simp only [dV,dW] at h1 h2
  exact address _ _ (stableDigit _ _ hb (npos m) (codeBound he).1 h0 h1)
    (stableDigit _ _ hb (npos m) (codeBound he).2 h0 h2)

def observation (m : ℕ) (w v : Field) (k : ℝ) :=
    (E m v w - E m v U)/(4*n m*k)
def Response (m : ℕ) (e : Edge) (a : ℝ) (w : Field) :=
    ∀ v : Field, E m v w - E m v U = a * drop e U * drop e v

/-- The one-drive, three-readout scheme has separation at least
    t/(64 n³) under unit l¹ drive and readout budgets. -/
theorem robust {m : ℕ} {e f : Edge} {a b t : ℝ} {w w' : Field}
    (he : Good m e) (hb : t ≤ b)
    (hw : Response m e a w) (hw' : Response m f b w')
    (h : ∀ v k, (v = U ∧ k = 4*n m) ∨ ((v = V ∨ v = W) ∧ k = 4*(n m)^2) →
      |observation m w v k - observation m w' v k| < t/(64*(n m)^3)) :
    e = f := by
  have hp := npos m
  unfold Response at hw hw'
  have aux (v : Field) (hv : v = V ∨ v = W) :
      4*|a*drop e v - b*drop f v| < t := by
    have h1 := h v (4*(n m)^2) (.inr ⟨hv,rfl⟩)
    simp only [observation,hw,hw',dU,mul_one,← sub_div,abs_div,
      abs_of_pos (show 0 < 4*n m*(4*(n m)^2) by positivity)] at h1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^3 by positivity)
    linarith
  apply decode he hb _ (aux V (.inl rfl)) (aux W (.inr rfl))
  have h1 := h U (4*n m) (.inl ⟨rfl,rfl⟩)
  simp only [observation,hw,hw',dU,mul_one,← sub_div,abs_div,
    abs_of_pos (show 0 < 4*n m*(4*n m) by positivity)] at h1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(n m)^2 by positivity)
  linarith

#print axioms drive
#print axioms pickupV
#print axioms pickupW
#print axioms robust
end
end Grid

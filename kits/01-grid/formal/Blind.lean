import Grid
import Moments

/-!
# Terminal-free columns and finite-mode separation bounds

These theorems prove the combinatorial and algebraic parts of the sparse
upper bounds. The inputs for the analytic part are explicit mode estimates.
The identification of those estimates with the mesh Green function is
an analytic step in the accompanying paper, outside this file.
-/
noncomputable section
namespace Blind
open Finset
set_option maxHeartbeats 1600000

/-- Here m is the last column, hence there are m+1 columns. -/
def radius (m k : ℕ) := (m-1) / (2*(2*k+1))

theorem radius_ceil {m : ℕ} (hm : 0 < m) (k : ℕ) :
    radius m k = ((m + 2*k) / (2*k+1) - 1)/2 := by
  have h : m + 2*k = m - 1 + (2*k+1) := by omega
  rw [h, Nat.add_div_right _ (by omega), Nat.add_sub_cancel,
    Nat.div_div_eq_div_mul, Nat.mul_comm _ 2]
  rfl

theorem radius_lower {m : ℕ} (hm : 0 < m) (k : ℕ) :
    m ≤ 2*(2*k+1)*(radius m k+1) := by
  have h := Nat.lt_mul_div_succ (m-1) (show 0 < 2*(2*k+1) by omega)
  unfold radius
  omega

/-- Partition the columns 1,...,2d(2k+1) into 2k+1 blocks of length
2d. A projected terminal set of size at most 2k misses one entire block. -/
theorem empty_gap {m k : ℕ} (S : Finset ℕ) (hs : S.card ≤ 2*k)
    (hd : 0 < radius m k) :
    ∃ x : ℕ, radius m k ≤ x ∧ x+1+radius m k ≤ m ∧
      ∀ s ∈ S, s+radius m k ≤ x ∨ x+1+radius m k ≤ s := by
  let d := radius m k
  let T := S.image (fun s => (s-1)/(2*d))
  have ht : T.card ≤ 2*k := card_image_le.trans hs
  have hex : ∃ i ∈ range (2*k+1), i ∉ T := by
    by_contra hx
    have hsub : range (2*k+1) ⊆ T := by
      intro i hi
      by_contra h
      exact hx ⟨i,hi,h⟩
    have h := card_le_card hsub
    rw [card_range] at h
    omega
  obtain ⟨i,hi,hni⟩ := hex
  rw [mem_range] at hi
  have hd' : 0 < 2*d := by unfold d; omega
  have hmax : (i+1)*(2*d) ≤ m-1 := by
    calc
      _ ≤ (2*k+1)*(2*d) := Nat.mul_le_mul_right _ hi
      _ = d * (2*(2*k+1)) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  rw [Nat.add_mul, one_mul] at hmax
  change 0 < d at hd
  refine ⟨i*(2*d)+d, ?_, ?_, ?_⟩
  · exact Nat.le_add_left _ _
  · change i*(2*d)+d+1+d ≤ m
    omega
  · intro s hmem
    change s+d ≤ i*(2*d)+d ∨ i*(2*d)+d+1+d ≤ s
    by_contra h
    have heq : (s-1)/(2*d) = i := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, one_mul]
        omega
    exact hni (mem_image.mpr ⟨s,hmem,heq⟩)

/-- Projecting any chosen family of pairs to its occupied columns. -/
theorem pair_gap {m k : ℕ} {T : Type*} (probes : Finset T) (a b : T → ℕ)
    (h : probes.card ≤ k) (hd : 0 < radius m k) :
    ∃ x : ℕ, radius m k ≤ x ∧ x+1+radius m k ≤ m ∧
      ∀ p ∈ probes,
        (a p + radius m k ≤ x ∨ x+1+radius m k ≤ a p) ∧
        (b p + radius m k ≤ x ∨ x+1+radius m k ≤ b p) := by
  let S := probes.image a ∪ probes.image b
  have hs : S.card ≤ 2*k := by
    apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h)
  obtain ⟨x,hx,hm,he⟩ := empty_gap S hs hd
  exact ⟨x,hx,hm,fun p hp =>
    ⟨he _ (mem_union_left _ (mem_image_of_mem a hp)),
     he _ (mem_union_right _ (mem_image_of_mem b hp))⟩⟩

def power (R d a : ℝ) := d / (1 - d*R) * a^2

/-- Choosing a prescribed inverse gain is always possible in the stated
range. The choice depends on the fault, never on the test current. -/
theorem tune {R c : ℝ} (hr : 0 ≤ R) (hu : R ≤ 1) (hc : 1 ≤ c) (hc' : c ≤ 9) :
    1/10 ≤ 1/(c+R) ∧ 1/(c+R) ≤ 1 ∧ ∀ a, power R (1/(c+R)) a = a^2/c := by
  have h : 0 < c+R := by linarith
  have hc0 : 0 < c := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ h]; linarith
  · rw [div_le_iff₀ h]; linarith
  · intro a
    rw [power, show 1 - 1/(c+R)*R = c/(c+R) by field_simp]
    field_simp

private theorem sq_diff {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A)
    (h : |a-b| ≤ B) : |a^2-b^2| ≤ 2*A*B := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul ((abs_add_le a b).trans (by linarith)) h (abs_nonneg _)
    (by linarith [abs_nonneg a])

/-- From the drop and diagonal estimates to the actual power difference. -/
theorem full_bound {R S D a b : ℝ} (hd : 0 < D)
    (hr : R ≤ 3/5) (hs : S ≤ 3/5)
    (ha : |a| ≤ 5.2/D^2) (hb : |b| ≤ 5.2/D^2)
    (hdiff : |a-b| ≤ 15/D^3) (hdiag : |R-S| ≤ 16/(7*D)) :
    |power R 1 a - power S 1 b| < 800/D^5 := by
  have hgain (r : ℝ) (h : r ≤ 3/5) : |1/(1-r)| ≤ 5/2 := by
    have hp : 0 < 1-r := by linarith
    rw [abs_of_pos (by positivity), div_le_iff₀ hp]
    linarith
  have hn : 0 < 1-R := by linarith
  have hn' : 0 < 1-S := by linarith
  have hg : |1/(1-R)-1/(1-S)| ≤ (5/2)*(5/2)*(16/(7*D)) := by
    rw [show 1/(1-R)-1/(1-S) = 1/(1-R)*(1/(1-S))*(R-S) by field_simp,
      abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hgain _ hr) (hgain _ hs)
      (abs_nonneg _) (by norm_num)) hdiag (abs_nonneg _) (by norm_num)
  rw [show power R 1 a - power S 1 b =
    1/(1-R)*(a^2-b^2) + (1/(1-R)-1/(1-S))*b^2 by unfold power; ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  have hb2 : |b^2| ≤ (5.2/D^2)^2 := by
    rw [abs_sq]
    nlinarith only [sq_nonneg (5.2/D^2 - |b|), sq_abs b,
      mul_le_mul_of_nonneg_left hb (abs_nonneg b), mul_le_mul_of_nonneg_right hb
      (show 0 ≤ 5.2/D^2 by positivity)]
  apply lt_of_le_of_lt (add_le_add
    (mul_le_mul (hgain _ hr) (sq_diff ha hb hdiff) (abs_nonneg _) (by norm_num))
    (mul_le_mul hg hb2 (abs_nonneg _) (by positivity)))
  field_simp
  norm_num
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ) < D^10 by positivity]

/-- Simultaneous choice of two different losses for the same-column,
different-depth obstruction. -/
theorem variable_bound {R S D a b : ℝ} (hd : 0 < D)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hs : 0 ≤ S) (hs' : S ≤ 1)
    (ha : |a| ≤ 5.2/D^2) (hb : |b/2| ≤ 5.2/D^2)
    (hdiff : |a-b/2| ≤ 58/D^4) :
    |power R (1/(1+R)) a - power S (1/(4+S)) b| < 610/D^6 := by
  rw [(tune hr hr' (c:=1) (by norm_num) (by norm_num)).2.2 a,
      (tune hs hs' (c:=4) (by norm_num) (by norm_num)).2.2 b,
      div_one, show b^2/4 = (b/2)^2 by ring]
  apply lt_of_le_of_lt (sq_diff ha hb hdiff)
  field_simp
  norm_num
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ) < D^6 by positivity]

/-- Convert a bound on each source to a bound on a loaded mode. -/
theorem load_bound {T : Type*} [Fintype T] (b f : T → ℝ) {c : ℝ}
    (hb : ∑ i, |b i| ≤ 2) (hc : 0 ≤ c) (hf : ∀ i, |f i| ≤ c) :
    |∑ i, b i * f i| ≤ 2 * c := by
  calc
    _ ≤ ∑ i, |b i * f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |b i| * c := sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hb hc

/-- The aggregate mode in a load is X = ∑ b_s C_p(r_s) G_p(x,s).
The pointwise Green bounds supply assumptions hx and hy. -/
theorem two_columns {T : Type*} [Fintype T] (b C G H : T → ℝ)
    {t q : ℝ} (hq : 0 ≤ q) (hb : ∑ i, |b i| ≤ 2)
    (hc : ∀ i, |C i| ≤ 1) (hx : ∀ i, |t * G i| ≤ (5/4)*q)
    (hy : ∀ i, |t * H i| ≤ (5/4)*q) (hxy : ∀ i, |G i-H i| ≤ q) :
    let X := ∑ i, b i * (C i * G i)
    let Y := ∑ i, b i * (C i * H i)
    |t * X| ≤ (5/2) * q ∧ |t * Y| ≤ (5/2) * q ∧ |X - Y| ≤ 2*q := by
  have aux (F : T → ℝ) (h : ∀ i, |t * F i| ≤ (5/4)*q) :
      |t * ∑ i, b i * (C i * F i)| ≤ (5/2) * q := by
    rw [show t * (∑ i, b i * (C i * F i)) = ∑ i, b i * (C i * (t * F i)) by
      rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)]
    rw [show (5/2) * q = 2 * (5/4*q) by ring]
    apply load_bound b _ hb (by positivity)
    intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (h i)
  refine ⟨aux G hx, aux H hy, ?_⟩
  dsimp
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  apply load_bound b _ hb hq
  intro i
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (hxy i)

def series (l : ℕ) (N : ℝ) (f : ℕ → ℝ) := (2/N) * ∑ i ∈ range l, f i

lemma series_sub (l : ℕ) (N : ℝ) (f g : ℕ → ℝ) :
    series l N f - series l N g = series l N (fun i => f i - g i) := by
  rw [series,series,series,← mul_sub, sum_sub_distrib]

lemma dominate {l : ℕ} {N k M : ℝ} {f g : ℕ → ℝ} (hN : 0 < N)
    (hk : 0 ≤ k) (h : ∀ i ∈ range l, |f i| ≤ k*g i)
    (hg : ∑ i ∈ range l, g i ≤ M) : |series l N f| ≤ (2/N) * k * M := by
  rw [series,abs_mul,abs_of_pos (show (0:ℝ) < 2/N by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum h).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hg hk)

/-- Each mode is indexed by i=p-1. X,Y are the loaded Green
coefficients for the two adjacent columns. h is the first normal drop
of the cosine basis function, c its cosine multiplier for the second
drop, and diag the difference between the two Green diagonals. -/
structure Modes (l : ℕ) (N D q : ℝ) where
  t : ℕ → ℝ
  h : ℕ → ℝ
  c : ℕ → ℝ
  X : ℕ → ℝ
  Y : ℕ → ℝ
  diag : ℕ → ℝ
  hN : 0 < N
  hD : 0 < D
  half : 2*D ≤ N
  hq : 0 ≤ q
  decay : let z := 7*D/(4*N)
          q*(1+z/2+z^2/12) ≤ 1-z/2+z^2/12
  ht : ∀ i ∈ range l, 0 ≤ t i
  small : ∀ i ∈ range l, t i ≤ ((22/7)/N)*((i:ℝ)+1)
  hh : ∀ i ∈ range l, |h i| ≤ (t i)^2
  hh' : ∀ i ∈ range l, |h i| ≤ 2
  hc : ∀ i ∈ range l, |c i| ≤ 1
  cancel : ∀ i ∈ range l, 1 - c i = (t i)^2/2
  hx : ∀ i ∈ range l, |t i * X i| ≤ (5/2)*q^(i+1)
  hy : ∀ i ∈ range l, |t i * Y i| ≤ (5/2)*q^(i+1)
  hxy : ∀ i ∈ range l, |X i-Y i| ≤ 2*q^(i+1)
  hdiag : ∀ i ∈ range l, |diag i| ≤ (q^(i+1))^2

variable {l : ℕ} {N D q : ℝ} (M : Modes l N D q)

def Modes.left := series l N (fun i => M.h i * M.X i)
def Modes.right := series l N (fun i => M.h i * M.Y i)
def Modes.deep := 2 * series l N (fun i => M.h i * M.X i * M.c i)
def Modes.deltaR := series l N (fun i => (M.h i)^2 * M.diag i)

lemma first_mode {h t X a b : ℝ} (ht : 0 ≤ t) (hta : t ≤ a)
    (hh : |h| ≤ t^2) (hX : |t*X| ≤ b) :
    |h*X| ≤ a*b := by
  calc
    _ = |h| * |X| := abs_mul _ _
    _ ≤ t^2*|X| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = t*|t*X| := by rw [abs_mul,abs_of_nonneg ht]; ring
    _ ≤ _ := mul_le_mul hta hX (abs_nonneg _) (ht.trans hta)

lemma first_constant (hn : 0 < N) (hd : 0 < D) :
    (2/N) * ((5/2)*((22/7)/N)) * (1/(7*D/(4*N))^2) ≤ 5.2/D^2 := by
  field_simp
  norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < N^2 * D^2 by positivity]

lemma second_constant (hn : 0 < N) (hd : 0 < D) :
    (2/N) * (2*((22/7)/N)^2) * (2.002/(7*D/(4*N))^3) ≤ 15/D^3 := by
  field_simp
  norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < N^3 * D^3 by positivity]

lemma third_constant (hn : 0 < N) (hd : 0 < D) :
    (2/N) * ((5/4)*((22/7)/N)^3) * (7/(7*D/(4*N))^4) ≤ 58/D^4 := by
  field_simp
  norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < N^4 * D^4 by positivity]

lemma diagonal_constant (hn : 0 < N) (hd : 0 < D) :
    (2/N) * 4 * (1/(2*(7*D/(4*N)))) ≤ 16/(7*D) := by
  field_simp
  norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < N^1 * D^1 by positivity]

/-- The finite-mode calculation handles the three voltage drops and
the resistance variation together. No infinite-series limit is used. -/
theorem loaded_estimates :
    |M.left| ≤ 5.2/D^2 ∧ |M.right| ≤ 5.2/D^2 ∧ |M.deep/2| ≤ 5.2/D^2 ∧
    |M.left - M.right| ≤ 15/D^3 ∧ |M.left - M.deep/2| ≤ 58/D^4 ∧
    |M.deltaR| ≤ 16/(7*D) := by
  have hn := M.hN
  have hd := M.hD
  have hq := M.hq
  let z := 7*D/(4*N)
  have hz : 0 < z := by unfold z; positivity
  have hzt : z ≤ 7/8 := by
    unfold z
    rw [div_le_iff₀ (by positivity)]
    linarith only [M.half]
  obtain ⟨h1,h2,h3,h0⟩ := moments l hq hz hzt M.decay
  have hfirst (X : ℕ → ℝ) (hX : ∀ i ∈ range l, |M.t i * X i| ≤ (5/2)*q^(i+1))
      (i : ℕ) (hi : i ∈ range l) :
      |M.h i * X i| ≤ (5/2)*((22/7)/N)*(((i:ℝ)+1)^1 * q^(i+1)) := by
    apply (first_mode (M.ht i hi) (M.small i hi) (M.hh i hi) (hX i hi)).trans
    exact le_of_eq (by ring)
  have hdeep : M.deep/2 = series l N (fun i => M.h i * M.X i * M.c i) := by
    rw [Modes.deep]; ring
  rw [hdeep]
  refine ⟨(dominate hn (by positivity) (hfirst M.X M.hx) h1).trans
      (first_constant hn hd),
    (dominate hn (by positivity) (hfirst M.Y M.hy) h1).trans
      (first_constant hn hd),?_,?_,?_,?_⟩
  · apply le_trans _ (first_constant hn hd)
    apply dominate hn (by positivity) _ h1
    intro i hi
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (M.hc i hi)).trans
      (hfirst M.X M.hx i hi)
  · rw [Modes.left, Modes.right,series_sub]
    apply le_trans _ (second_constant hn hd)
    apply dominate hn (by positivity) _ h2
    intro i hi
    rw [← mul_sub, abs_mul]
    have ht := pow_le_pow_left₀ (M.ht i hi) (M.small i hi) 2
    apply (mul_le_mul ((M.hh i hi).trans ht) (M.hxy i hi)
      (abs_nonneg _) (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  · rw [Modes.left,series_sub]
    apply le_trans _ (third_constant hn hd)
    apply dominate hn (by positivity) _ h3
    intro i hi
    rw [show M.h i * M.X i - M.h i * M.X i * M.c i =
      M.h i * M.X i * (1 - M.c i) by ring, M.cancel i hi, abs_mul,
      abs_of_nonneg (show 0 ≤ (M.t i)^2/2 by positivity)]
    have ht := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (M.ht i hi) (M.small i hi) 2) (show (0:ℝ) ≤ 2 by norm_num)
    apply (mul_le_mul (hfirst M.X M.hx i hi) ht (by positivity)
      (by positivity)).trans
    exact le_of_eq (by ring)
  · apply le_trans _ (diagonal_constant hn hd)
    apply dominate hn (by norm_num) _ h0
    intro i hi
    rw [abs_mul, abs_sq]
    have hh' : (M.h i)^2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (M.hh' i hi) 2
      rw [sq_abs] at h
      norm_num at h
      exact h
    exact mul_le_mul hh' (M.hdiag i hi) (abs_nonneg _) (by norm_num)


/-- Agreement of the measured intact drops and resistances with a finite
mode expansion, for one load and one adjacent pair of columns. -/
def Representation (x : ℕ) (R a : Grid.Edge → ℝ) (D : ℝ) :=
  ∃ l N q, ∃ F : Modes l N D q,
    a (.Vt x 0) = F.left ∧ a (.Vt (x+1) 0) = F.right ∧
    a (.Vt x 1) = F.deep ∧ R (.Vt x 0) - R (.Vt (x+1) 0) = F.deltaR

/-- In any represented family, the same pair witnesses the bound for
every measurement. The two losses also work simultaneously, independently
of the load. Neither pair is selected after seeing the measurement. -/
theorem sparse {m k : ℕ} {L : Type*}
    (S : Finset ℕ) (hs : S.card ≤ 2*k) (hd : 0 < radius m k)
    (R : Grid.Edge → ℝ) (a : L → Grid.Edge → ℝ)
    (hr : ∀ e, Grid.Good m e → 0 ≤ R e ∧ R e ≤ 1)
    (hmid : ∀ i, 0 < i → i < m → R (.Vt i 0) ≤ 3/5)
    (hmodes : ∀ x, radius m k ≤ x → x+1+radius m k ≤ m →
      (∀ s ∈ S, s+radius m k ≤ x ∨ x+1+radius m k ≤ s) →
      ∀ j, Representation x R (a j) (radius m k)) :
    ∃ e f g : Grid.Edge, Grid.Good m e ∧ Grid.Good m f ∧ Grid.Good m g ∧
      e ≠ f ∧ e ≠ g ∧
      (∀ j, |power (R e) 1 (a j e) - power (R f) 1 (a j f)| < 800/(radius m k:ℝ)^5) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
        ∀ j, |power (R e) d (a j e) - power (R g) d' (a j g)| < 610/(radius m k:ℝ)^6) := by
  obtain ⟨x,hx,hx',ht⟩ := empty_gap S hs hd
  have hd' : 0 < (radius m k : ℝ) := by exact_mod_cast hd
  have he : Grid.Good m (.Vt x 0) := by simp [Grid.Good]; omega
  have hf : Grid.Good m (.Vt (x+1) 0) := by simp [Grid.Good]; omega
  have hg : Grid.Good m (.Vt x 1) := by simp [Grid.Good]; omega
  refine ⟨.Vt x 0,.Vt (x+1) 0,.Vt x 1,he,hf,hg,by simp,by simp,?_,?_⟩
  · intro j
    obtain ⟨l,N,q,F,ha,hb,_,hrd⟩ := hmodes x hx hx' ht j
    obtain ⟨hl,hr,_,hdif,_,hdiag⟩ := loaded_estimates F
    rw [ha,hb]
    exact full_bound hd' (hmid x (by omega) (by omega))
      (hmid (x+1) (by omega) (by omega)) hl hr hdif (by rw [hrd]; exact hdiag)
  · obtain ⟨h1,h2⟩ := hr _ he
    obtain ⟨h3,h4⟩ := hr _ hg
    obtain ⟨h5,h6,_⟩ := tune h1 h2 (c:=1) (by norm_num) (by norm_num)
    obtain ⟨h7,h8,_⟩ := tune h3 h4 (c:=4) (by norm_num) (by norm_num)
    refine ⟨_,_,h5,h6,h7,h8,?_⟩
    intro j
    obtain ⟨l,N,q,F,ha,_,hb,_⟩ := hmodes x hx hx' ht j
    obtain ⟨hl,_,hdp,_,hdif,_⟩ := loaded_estimates F
    rw [ha,hb]
    exact variable_bound hd' h1 h2 h3 h4 hl hdp hdif

#print axioms radius_ceil
#print axioms pair_gap
#print axioms two_columns
#print axioms loaded_estimates
#print axioms sparse
end Blind

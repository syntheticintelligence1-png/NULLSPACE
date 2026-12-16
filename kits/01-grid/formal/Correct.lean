import Contact

/-!
# A universal contact correction for horizontally targeted measurements

The channel is represented by its intact baseline b at unit conductance
and the coefficient F of each independent contact resistance. The only
support assumption is that F vanishes away from the top and bottom rows.
Two extra taps on the left side impose balance and the first moment.
-/
noncomputable section
namespace Grid.Contact
open Grid Finset
variable {m : ℕ}
set_option maxHeartbeats 1800000

def verticalCurrent (s : Node m) := current m s.2.val
def height (s : Node m) : ℝ := s.2.val

def Corrects (F : Node m → ℝ) (b : ℝ) (h : Node m → ℝ) : Prop :=
  (∀ s, h s ≠ 0 → s.2.val = 0 ∨ s.2.val = m ∨
    (s.1.val = 0 ∧ (s.2.val = 1 ∨ s.2.val = m-1))) ∧
  (∑ s, h s) = 0 ∧ (∑ s, h s * height s) = -b ∧
  (∀ s, h s * verticalCurrent s = -F s)

lemma solve_moments {B M b C : ℝ} (hm : 3 ≤ m) (hc : 0 ≤ C)
    (hB : |B| ≤ C*n m) (hM : |M| ≤ m*(C*n m)) (hb : |b| ≤ C*(n m)^2) :
    ∃ α β : ℝ, B + α + β = 0 ∧ M + α + β * ((m:ℝ)-1) = -b ∧
      |α| + |β| ≤ 17*C*n m := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ)-2 := by linarith
  have hn := npos m
  let β := (B-b-M)/((m:ℝ)-2)
  let α := -B-β
  have hβ : |β| ≤ 8 * C*n m := by
    rw [show β = _ from rfl, abs_div,abs_of_pos hm0, div_le_iff₀ hm0]
    calc
      _ ≤ |B-b| + |M| := abs_sub _ _
      _ ≤ (|B| + |b|) + |M| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (C*n m + C*(n m)^2) + m*(C*n m) := add_le_add (add_le_add hB hb) hM
      _ ≤ _ := by
        have h0 := mul_nonneg (show 0 ≤ (m:ℝ)-3 by linarith) (mul_nonneg hc hn.le)
        unfold n at *
        linarith only [h0]
  refine ⟨α,β,by unfold α; ring,?_,?_⟩
  · have hid : β * ((m:ℝ)-2) = B-b-M := div_mul_cancel₀ _ hm0.ne'
    unfold α
    linarith only [hid]
  · have hα : |α| ≤ |B|+|β| := by
      unfold α
      simpa using abs_sub (-B) β
    linarith only [hα,hβ,hB]

lemma inject (s₀ : Node m) (a : ℝ) (v : Node m → ℝ) :
    ∑ s : Node m, (if s = s₀ then a else 0) * v s = a * v s₀ := by
  simp [ite_mul]

theorem correction (hm : 3 ≤ m) (F : Node m → ℝ) (b C : ℝ) (hc : 0 ≤ C)
    (hs : ∀ s, F s ≠ 0 → s.2.val = 0 ∨ s.2.val = m)
    (hF : ∑ s, |F s| ≤ C*n m) (hb : |b| ≤ C*(n m)^2) :
    ∃ h : Node m → ℝ, Corrects F b h ∧ (∑ s, |h s|) ≤ 18*C*n m := by
  let h₀ (s : Node m) := -(verticalCurrent s * F s)
  have hv (s : Node m) : |verticalCurrent s| ≤ 1 := by
    unfold verticalCurrent current
    split_ifs <;> norm_num
  have h₀abs (s : Node m) : |h₀ s| ≤ |F s| := by
    rw [show h₀ s = _ from rfl,abs_neg,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hv s)
  have hsum : ∑ s, |h₀ s| ≤ C*n m := (sum_le_sum (fun i _ => h₀abs i)).trans hF
  have hB : |∑ s, h₀ s| ≤ C*n m := (abs_sum_le_sum_abs _ _).trans hsum
  have hM : |∑ s, h₀ s * height s| ≤ m*(C*n m) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m))
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    rw [abs_mul,mul_comm,abs_of_nonneg (show 0 ≤ height s by unfold height; positivity)]
    exact mul_le_mul_of_nonneg_right (by
      unfold height; exact_mod_cast (Nat.le_of_lt_succ s.2.isLt)) (abs_nonneg _)
  obtain ⟨α,β,h1,h2,h3⟩ := solve_moments hm hc hB hM hb
  let p : Node m := (0,⟨1,by omega⟩)
  let q : Node m := (0,⟨m-1,by omega⟩)
  let h (s : Node m) := h₀ s + (if s = p then α else 0) + (if s = q then β else 0)
  refine ⟨h,⟨?_,?_,?_,?_⟩,?_⟩
  · intro s hne
    by_cases hp : s = p
    · subst s; exact .inr (.inr ⟨rfl,.inl rfl⟩)
    by_cases hq : s = q
    · subst s; exact .inr (.inr ⟨rfl,.inr rfl⟩)
    have hf : F s ≠ 0 := by
      intro hf
      simp [h,h₀,hp,hq,hf] at hne
    exact (hs s hf).imp_right (fun a => .inl a)
  · simpa [h,sum_add_distrib] using h1
  · simp only [h,add_mul,sum_add_distrib,inject]
    rw [show height p = 1 by simp [height,p],
      show height q = (m:ℝ)-1 by simp [height,q,Nat.cast_sub (by omega : 1 ≤ m)]]
    simpa using h2
  · intro s
    have hbase : h₀ s * verticalCurrent s = -F s := by
      by_cases hf : F s = 0
      · simp [h₀,hf]
      rcases hs s hf with hh | hh
      · unfold h₀ verticalCurrent current; rw [hh]; simp [show 0 ≠ m by omega]
      · unfold h₀ verticalCurrent current; rw [hh]; simp [show m ≠ 0 by omega]
    have hp : verticalCurrent p = 0 := by
      simp [verticalCurrent,current,p,show 1 ≠ m by omega]
    have hq : verticalCurrent q = 0 := by
      simp [verticalCurrent,current,q,show m-1 ≠ m by omega,show m-1 ≠ 0 by omega]
    unfold h
    rw [← hbase]
    by_cases hp₀ : s = p
    · rw [hp₀,hp]; simp
    by_cases hq₀ : s = q
    · rw [hq₀,hq]; simp
    simp [hp₀,hq₀]
  · calc
      _ ≤ ∑ s, (|h₀ s| + |if s = p then α else 0| + |if s = q then β else 0|) := by
        apply sum_le_sum
        intro s _
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = (∑ s, |h₀ s|) + |α| + |β| := by
        simp [sum_add_distrib,apply_ite abs]
      _ ≤ _ := by linarith only [hsum,h3]


/-- A horizontal fault has zero drive-field drop in the Y experiment.
Thus even its damaged-state voltage differs from Y/c only by a reference. -/
theorem horizontal_quiet {x y : ℕ} (he : Good m (.H x y))
    {d c : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 < c)
    {w : Field} (hw : Driven m (.H x y) d c Y w) :
    ∃ z : ℝ, ∀ s : Node m, sample m w s = c⁻¹ * height s + z := by
  have hm : 0 < m := Nat.zero_lt_of_lt he.1
  obtain ⟨p,hp,_,_,hlo,_⟩ := grid_dipole hm he hd hd'
  obtain ⟨z,hz⟩ := decompose hc hp (by linarith) hw
  refine ⟨z,?_⟩
  intro s
  have h := hz s.1.val (Nat.le_of_lt_succ s.1.isLt) s.2.val (Nat.le_of_lt_succ s.2.isLt)
  simpa [sample,drop,Y,height] using h

/-- Cancellation holds for every independent contact voltage contribution
of the form r times drive current, and every additive reference z. -/
theorem cancel_nuisance {F h : Node m → ℝ} {b : ℝ} (H : Corrects F b h)
    (r : Node m → ℝ) (c z : ℝ) :
    b/c + (∑ s, F s*r s) +
      (∑ s, h s*(c⁻¹*height s + z + verticalCurrent s*r s)) = 0 := by
  have hp (s : Node m) :
      h s*(c⁻¹*height s + z + verticalCurrent s*r s) =
      c⁻¹*(h s*height s) + h s*z - F s*r s := by
    rw [show F s = -(h s*verticalCurrent s) by rw [H.2.2.2 s,neg_neg]]
    ring
  simp only [hp,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,H.2.1,H.2.2.1]
  ring

/-- The correction is chosen before the loss, bulk conductance, contact
resistances, and voltage offset are known. The desired component, denoted
by signal, is left unchanged. Here n = m+1 and m ≥ 3. -/
theorem corrected_channel (hm : 3 ≤ m) (F : Node m → ℝ) (b C : ℝ) (hc : 0 ≤ C)
    (hs : ∀ s, F s ≠ 0 → s.2.val = 0 ∨ s.2.val = m)
    (hF : ∑ s, |F s| ≤ C*n m) (hb : |b| ≤ C*(n m)^2) :
    ∃ h : Node m → ℝ, Corrects F b h ∧ (∑ s, |h s|) ≤ 18*C*n m ∧
      ∀ x y, Good m (.H x y) → ∀ d c : ℝ, 0 ≤ d → d ≤ 1 → 0 < c →
      (∃ w, Driven m (.H x y) d c Y w) ∧
      ∀ w, Driven m (.H x y) d c Y w → ∀ (r : Field) (a signal : ℝ),
        (signal + b/c + ∑ s, F s * sample m r s) +
        (∑ s, h s * sample m (rawY m r a w) s) = signal := by
  obtain ⟨h,hc0,hsize⟩ := correction hm F b C hc hs hF hb
  refine ⟨h,hc0,hsize,?_⟩
  intro x y he d c hd hd' hp
  refine ⟨solve (by omega) he hd hd' hp Y,?_⟩
  intro w hw r a signal
  obtain ⟨z,hz⟩ := horizontal_quiet he hd hd' hp hw
  have hraw (s : Node m) : sample m (rawY m r a w) s =
      c⁻¹*height s + (z+a) + verticalCurrent s * sample m r s := by
    change sample m w s + a + verticalCurrent s * sample m r s = _
    rw [hz]; ring
  simp only [hraw]
  linarith only [cancel_nuisance hc0 (sample m r) c (z+a)]


/-- Encoding a current vector by its intact unit-grid potential. -/
def Encodes (A : Field) (I : Node m → ℝ) :=
  ∀ v, E m A v = ∑ s, I s * sample m v s

theorem balanced {A : Field} {I : Node m → ℝ} (h : Encodes A I) :
    ∑ s, I s = 0 := by
  simpa [E,line,sample] using (h (fun _ _ => 1)).symm

/-- A single weighted voltage measurement with contact drops. -/
def transfer (I J : Node m → ℝ) (w r : Field) (z : ℝ) :=
  ∑ s, J s * (sample m w s + z + I s * sample m r s)

theorem transfer_formula {e : Edge} {A B w p : Field} {I J : Node m → ℝ}
    {d c : ℝ} (hc : 0 < c) (hp : ∀ v, E m p v = drop e v)
    (hn : 1-d*drop e p ≠ 0) (hw : Driven m e d c A w) (hJ : Encodes B J)
    (r : Field) (z : ℝ) :
    transfer I J w r z = d/(1-d*drop e p)/c*drop e A*drop e B +
      E m A B/c + ∑ s, (I s*J s) * sample m r s := by
  obtain ⟨a,ha⟩ := decompose hc hp hn hw
  let q := d/(1-d*drop e p)/c * drop e A
  have hterm (s : Node m) : J s * (sample m w s + z + I s * sample m r s) =
      q*(J s*sample m p s) + (J s*sample m A s)/c + J s*(a+z) +
        (I s*J s)*sample m r s := by
    have hx : sample m w s = c⁻¹ * sample m A s + q * sample m p s + a :=
      ha s.1.val (Nat.le_of_lt_succ s.1.isLt) s.2.val (Nat.le_of_lt_succ s.2.isLt)
    rw [hx]
    ring
  simp only [transfer,hterm,sum_add_distrib,← mul_sum,← sum_div,← sum_mul,
    balanced hJ,zero_mul,add_zero]
  rw [← hJ p, ← hJ A, symmE m B p, hp, symmE m B A]

variable {T : Type*} [Fintype T]

def products (a : T → ℝ) (I J : T → Node m → ℝ) (s : Node m) :=
  ∑ k, a k * (I k s * J k s)

def intactTerm (m : ℕ) (a : T → ℝ) (A B : T → Field) :=
  ∑ k, a k * E m (A k) (B k)

def edgeTerm (a : T → ℝ) (A B : T → Field) (e : Edge) :=
  ∑ k, a k * (drop e (A k) * drop e (B k))

theorem combine {e : Edge} {A B w : T → Field} {p : Field} {I J : T → Node m → ℝ}
    {d c : ℝ} (hc : 0 < c) (hp : ∀ v, E m p v = drop e v)
    (hn : 1-d*drop e p ≠ 0) (hw : ∀ k, Driven m e d c (A k) (w k))
    (hJ : ∀ k, Encodes (B k) (J k)) (r : Field) (z a : T → ℝ) :
    ∑ k, a k * transfer (I k) (J k) (w k) r (z k) =
      d/(1-d*drop e p)/c*edgeTerm a A B e + intactTerm m a A B/c +
      ∑ s, products a I J s * sample m r s := by
  simp only [fun k => transfer_formula (I:=I k) hc hp hn (hw k) (hJ k) r (z k),
    products,edgeTerm,intactTerm,sum_mul,mul_add,mul_sum,sum_add_distrib,sum_div]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun s k => a k * (I k s * J k s) * sample m r s)]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  congr 1
  · ring
  · exact sum_congr rfl (fun _ _ => by ring)

/-- One correction chosen in advance for any finite family of transfers.
All current vectors are specified by their intact voltage potentials.
The two bounds and the support condition concern only the known design.
-/
theorem family_correct (hm : 3 ≤ m) (A B : T → Field) (I J : T → Node m → ℝ)
    (a : T → ℝ) (hI : ∀ k, Encodes (A k) (I k)) (hJ : ∀ k, Encodes (B k) (J k))
    (C : ℝ) (hc : 0 ≤ C)
    (hs : ∀ s, products a I J s ≠ 0 → s.2.val = 0 ∨ s.2.val = m)
    (hF : ∑ s, |products a I J s| ≤ C*n m)
    (hb : |intactTerm m a A B| ≤ C*(n m)^2) :
    (∀ k, ∑ s, I k s = 0) ∧
    ∃ h : Node m → ℝ, Corrects (products a I J) (intactTerm m a A B) h ∧
      (∑ s, |h s|) ≤ 18*C*n m ∧
      ∀ x y, Good m (.H x y) → ∀ d c : ℝ, 0 ≤ d → d ≤ 1 → 0 < c →
      ∃ (p : Field) (q : ℝ),
        (∀ v, E m p v = drop (.H x y) v) ∧ q = d/(1-d*drop (.H x y) p)/c ∧
        d/c ≤ q ∧ q ≤ 4*d/c ∧
        (∃ u, Driven m (.H x y) d c Y u) ∧
        (∀ k, ∃ w, Driven m (.H x y) d c (A k) w) ∧
        ∀ (w : T → Field) (u r : Field) (z : T → ℝ) (z₀ : ℝ),
         (∀ k, Driven m (.H x y) d c (A k) (w k)) →
         Driven m (.H x y) d c Y u →
         (∑ k, a k * transfer (I k) (J k) (w k) r (z k)) +
           (∑ s, h s * sample m (rawY m r z₀ u) s) = q * edgeTerm a A B (.H x y) := by
  obtain ⟨h,hcorrect,hsize,hchannel⟩ := corrected_channel hm _ _ C hc hs hF hb
  refine ⟨fun k => balanced (hI k),h,hcorrect,hsize,?_⟩
  intro x y he d c hd hd' hc'
  obtain ⟨p,hp,_,_,hlo,hl,hr⟩ := grid_dipole (by omega) he hd hd'
  obtain ⟨hex,hy⟩ := hchannel x y he d c hd hd' hc'
  refine ⟨p,_,hp,rfl,div_le_div_of_nonneg_right hl hc'.le,
    div_le_div_of_nonneg_right hr hc'.le,hex,
    fun k => solve (by omega) he hd hd' hc' (A k),?_⟩
  intro w u r z z₀ hw hu
  rw [combine hc' hp (by linarith) hw hJ r z a]
  exact hy u hu r z₀ _

#print axioms correction
#print axioms horizontal_quiet
#print axioms cancel_nuisance
#print axioms corrected_channel
#print axioms transfer_formula
#print axioms family_correct
end Grid.Contact

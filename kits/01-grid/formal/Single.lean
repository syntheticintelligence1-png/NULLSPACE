import Decode
import Bridge

/-!
One signed transfer readout, using two discrete harmonic exponentials.
The two rational bases separate the diagonal level, horizontal position,
and direction. The resulting precision cost grows exponentially with
the number of grid vertices.
-/
noncomputable section
namespace Grid.Single
open Grid Grid.Edge Finset
set_option maxHeartbeats 2200000
variable {m : ℕ}

def wave (a b : ℝ) : Field := fun i j => a^i * b^j

private theorem geometric_parts (m : ℕ) (u v : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hu : ∀ i, u (i+1) = a*u i) :
    line m u v = ((a-1)*u m*v m + (a⁻¹-1)*u 0*v 0) -
      (a+a⁻¹-2)*(∑ i ∈ range (m+1), u i*v i) := by
  induction m with
  | zero => simp [line]; ring
  | succ m ih =>
    rw [line,sum_range_succ,← line,ih,sum_range_succ (fun i => u i*v i) (m+1),hu m]
    field_simp
    ring

private theorem wave_parts (m : ℕ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hh : a+a⁻¹+b+b⁻¹=4) (v : Field) :
    E m (wave a b) v =
      ∑ i ∈ range (m+1),
        (((a-1)*wave a b m i*v m i + (a⁻¹-1)*wave a b 0 i*v 0 i) +
        ((b-1)*wave a b i m*v i m + (b⁻¹-1)*wave a b i 0*v i 0)) := by
  have h (j : ℕ) := geometric_parts m (fun i => wave a b i j) (fun i => v i j) a ha
    (by intro i; simp only [wave,pow_succ]; ring)
  have k (i : ℕ) := geometric_parts m (wave a b i) (v i) b hb
    (by intro j; simp only [wave,pow_succ]; ring)
  simp only [E,h,k,sum_sub_distrib,←mul_sum,sum_add_distrib]
  rw [sum_comm (f := fun i j => wave a b i j*v i j)]
  linear_combination -(∑ j ∈ range (m+1), ∑ i ∈ range (m+1), wave a b i j*v i j)*hh

def budget (m : ℕ) (M : ℝ) := n m * (8*M*M^(2*m))

private theorem wave_budget (m : ℕ) {a b M : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hh : a+a⁻¹+b+b⁻¹=4) (hm : 1 ≤ M)
    (ha1 : |a| ≤ M) (ha2 : |a⁻¹| ≤ M)
    (hb1 : |b| ≤ M) (hb2 : |b⁻¹| ≤ M) :
    Controlled m (wave a b) (budget m M) := by
  intro v z hz hv
  have hp : 0 < M := by linarith
  have bound (c : ℝ) (hc : |c| ≤ M) (i j : ℕ) (hij : Rim m i j) :
      |(c-1)*wave a b i j*v i j| ≤ 2*M*M^(2*m)*z := by
    rw [wave,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow]
    apply mul_le_mul _ (hv i j hij) (abs_nonneg _) (by positivity)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith [abs_sub c 1, abs_one (α:=ℝ)]
    · apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha1 i)
        (pow_le_pow_left₀ (abs_nonneg _) hb1 j) (by positivity) (by positivity)).trans
      rw [←pow_add]
      exact pow_le_pow_right₀ hm (by unfold Rim at hij; omega)
  rw [wave_parts m a b ha hb hh,budget,mul_assoc (n m)]
  apply sumBound
  intro i hi
  have h1 := bound a ha1 m i (by unfold Rim; omega)
  have h2 := bound a⁻¹ ha2 0 i (by unfold Rim; omega)
  have h3 := bound b hb1 i m (by unfold Rim; omega)
  have h4 := bound b⁻¹ hb2 i 0 (by unfold Rim; omega)
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  linarith only [h1,h2,h3,h4]

def s : ℝ := 1025*2049/1024
def g : ℝ := 1025/(1024*2049)
def radius (m : ℕ) : ℝ := 1000000000000000^(m+1)
def t (m : ℕ) : ℝ := (radius m+1)*(2*radius m+1) / radius m
def q (m : ℕ) : ℝ := radius m*(2*radius m+1) / (radius m+1)
def driveField (m : ℕ) := wave (t m) (-(q m))
def pickupField := wave s (-g)

private theorem rad_ge (m : ℕ) : 1024 ≤ radius m := by
  unfold radius
  exact le_trans (show (1024:ℝ) ≤ 1000000000000000^1 by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem props (m : ℕ) :
    radius m ≤ q m ∧ q m ≤ t m ∧ t m ≤ 2*q m ∧ t m ≤ 4*radius m ∧
    t m+(t m)⁻¹+(-q m)+(-q m)⁻¹=4 := by
  have h := rad_ge m
  have hp : 0 < radius m := by linarith
  unfold q t
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [sq_nonneg (radius m)]
  · rw [←mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    have h2 : (radius m + 1)^2 ≤ 2*(radius m)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*radius m+1 by positivity)]
  · rw [div_le_iff₀ hp]; nlinarith
  · field_simp; ring

theorem driveBudget (m : ℕ) :
    Controlled m (driveField m) (budget m (4*radius m)) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := props m
  have h := rad_ge m
  have hp : 1 ≤ q m := by linarith
  have ht := hp.trans h2
  apply wave_budget m (by linarith) (by linarith) h5 (by linarith)
  · rw [abs_of_pos (by linarith)]; exact h4
  · rw [abs_inv,abs_of_pos (by linarith)]
    exact (inv_le_one_of_one_le₀ ht).trans (by linarith)
  · rw [abs_neg,abs_of_pos (by linarith)]; linarith
  · rw [abs_inv,abs_neg,abs_of_pos (by linarith)]
    exact (inv_le_one_of_one_le₀ hp).trans (by linarith)

theorem pickupBudget (m : ℕ) : Controlled m pickupField (budget m 4096) := by
  unfold pickupField s g
  apply wave_budget <;> norm_num [abs_of_pos,abs_of_nonneg]

def Q (m : ℕ) := q m*g
def C (m : ℕ) := t m*s/Q m
def base (m : ℕ) := (q m+1)*(g+1)
def factor (m : ℕ) := (t m-1)*(s-1)/base m

theorem digitBounds (m : ℕ) : 1 ≤ base m ∧ 64 ≤ factor m ∧
    64*factor m ≤ C m ∧ 64*(C m)^m*factor m ≤ Q m := by
  obtain ⟨h1,h2,h3,h4,_⟩ := props m
  have h0 := rad_ge m
  have hq : 0 < Q m := by
    unfold Q g
    have : 0 < q m := by linarith
    positivity
  have hb : 1 ≤ base m := by unfold base g; linarith
  have hd : 64 ≤ factor m ∧ factor m ≤ 5000 := by
    unfold factor
    rw [le_div_iff₀ (by linarith : 0 < base m),div_le_iff₀ (by linarith : 0 < base m)]
    unfold base s g
    constructor <;> linarith
  have hc : 320000 ≤ C m ∧ C m ≤ 100000000 := by
    unfold C
    rw [le_div_iff₀ hq,div_le_iff₀ hq]
    unfold s Q g
    constructor <;> linarith
  refine ⟨hb,hd.1,by linarith,?_⟩
  have hle := pow_le_pow_left₀ (show 0 ≤ C m by linarith)
    (show C m ≤ 1000000000000000 by linarith) m
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 64)) hd.2
    (by linarith) (by positivity)).trans
  unfold Q g
  unfold radius at h1
  rw [pow_succ] at h1
  linarith [show 0 ≤ (1000000000000000:ℝ)^m by positivity]

def level : Edge → ℕ
  | H i j => i+j
  | Vt i j => i+j
def column : Edge → ℕ
  | H i _ => i
  | Vt i _ => i
def bit : Edge → ℕ
  | H _ _ => 1
  | Vt _ _ => 0

def code (m : ℕ) (e : Edge) :=
  base m * (Q m)^(level e) * (C m)^(column e) * (factor m)^(bit e)

private theorem constants (m : ℕ) : 1 ≤ base m ∧ 1 ≤ factor m ∧ 1 ≤ C m ∧ 1 ≤ Q m := by
  obtain ⟨hb,hd,hc,hq⟩ := digitBounds m
  have h : 1 ≤ C m := by linarith
  exact ⟨hb,by linarith,h,by nlinarith [one_le_pow₀ (n := m) h]⟩

theorem code_pos (m : ℕ) (e : Edge) : 1 ≤ code m e := by
  obtain ⟨hb,hd,hc,hq⟩ := constants m
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hq)) (one_le_pow₀ hc))
    (one_le_pow₀ hd)

theorem product_code (m : ℕ) (e : Edge) :
    drop e (driveField m)*drop e pickupField = code m e := by
  obtain ⟨hb,_,_,hq⟩ := constants m
  have hbase : base m ≠ 0 := by linarith
  have hQ : Q m ≠ 0 := by linarith
  have h (i j : ℕ) : wave (t m) (-q m) i j * wave s (-g) i j = Q m ^ (i+j)*C m^i := by
    rw [wave,wave,pow_add,mul_right_comm (Q m ^ i), ←mul_pow]
    rw [show Q m*C m = t m*s by unfold C; field_simp]
    rw [Q, mul_mul_mul_comm, ←mul_pow, ←mul_pow,neg_mul_neg]
  cases e with
  | H i j =>
    have hd (a b : ℝ) : drop (H i j) (wave a b) = wave a b i j * (a-1) := by
      rw [drop,wave,wave,pow_succ];ring
    rw [driveField,pickupField,hd,hd,mul_mul_mul_comm,h,code,level,column,bit,pow_one,
      show base m * Q m ^ (i+j) * C m ^ i * factor m =
        Q m ^ (i+j) * C m ^ i * (base m * factor m) by ring]
    rw [factor,mul_div_cancel₀ _ hbase]
  | Vt i j =>
    have hd (a b : ℝ) : drop (Vt i j) (wave a b) = wave a b i j * (b-1) := by
      rw [drop,wave,wave,pow_succ];ring
    rw [driveField,pickupField,hd,hd,mul_mul_mul_comm,h,code,level,column,bit,pow_zero,base]
    ring

private def beforeE (e f : Edge) :=
  level e < level f ∨ level e = level f ∧
    (column e < column f ∨ column e = column f ∧ bit e < bit f)

private theorem ordered (e f : Edge) (hne : e ≠ f) : beforeE e f ∨ beforeE f e := by
  cases e <;> cases f <;> simp [beforeE,level,column,bit] at * <;> omega

private theorem code_order {e f : Edge} (he : Good m e) (hef : beforeE e f) :
    64*code m e ≤ code m f := by
  obtain ⟨hb,hd,hc,hq⟩ := constants m
  obtain ⟨_,hd',hc',hq'⟩ := digitBounds m
  have h1 : 0 < base m := by linarith
  have h2 : 0 < C m := by linarith
  have h3 : 0 < Q m := by linarith
  have h4 : 0 < factor m := by linarith
  have hie : column e ≤ m := by cases e <;> simp only [column,Good] at * <;> omega
  have hde : (factor m)^(bit e) ≤ factor m := by
    cases e <;> simp [bit,hd]
  have hdf : 1 ≤ (factor m)^(bit f) := one_le_pow₀ hd
  unfold code
  rcases hef with h|⟨h,h'|⟨h',h''⟩⟩
  · calc
      _ ≤ 64*(base m*Q m^level e*C m^m*factor m) := by gcongr; exact hc
      _ = base m*Q m^level e*(64*C m^m*factor m) := by ring
      _ ≤ base m*Q m^level e*Q m := by gcongr
      _ = base m*Q m^(level e+1)*1*1 := by rw [pow_succ];ring
      _ ≤ _ := by
        have hle : level e+1 ≤ level f := h
        have hf := one_le_pow₀ (n:=column f) hc
        gcongr;exact hq
  · rw [h]
    calc
      _ ≤ 64*(base m*Q m^level f*C m^column e*factor m) := by gcongr
      _ = base m*Q m^level f*C m^column e*(64*factor m) := by ring
      _ ≤ base m*Q m^level f*C m^column e*C m := by gcongr
      _ = base m*Q m^level f*C m^(column e+1)*1 := by rw [pow_succ];ring
      _ ≤ _ := by
        have hle : column e+1 ≤ column f := h'
        gcongr; exact hc
  · have hd0 : bit e=0 := by cases e <;> cases f <;> simp [bit] at *
    have hd1 : bit f=1 := by cases e <;> cases f <;> simp [bit] at *
    rw [h,h',hd0,hd1,pow_zero,pow_one,mul_one,mul_comm (64:ℝ)]
    gcongr

/-- Normalize the drive and the pickup separately by their boundary
budgets. The argument w is the solution for the unscaled drive. -/
def scale (m : ℕ) := budget m (4*radius m) * budget m 4096

theorem scale_pos (m : ℕ) : 0 < scale m := by
  have hn := npos m
  have hr : 0 < radius m := by linarith [rad_ge m]
  unfold scale budget
  positivity

def reading (m : ℕ) (w : Field) :=
  (E m pickupField w - E m pickupField (driveField m))/scale m

private theorem raw_lower {e f : Edge} {d d' : ℝ} {w w' : Field}
    (hm : 0 < m) (he : Good m e) (hf : Good m f)
    (hd : 1/10 ≤ d) (hd1 : d ≤ 1) (hd' : 1/10 ≤ d') (hd1' : d' ≤ 1)
    (hw : Responds m e d (driveField m) w) (hw' : Responds m f d' (driveField m) w')
    (h : beforeE e f) : 1 / scale m ≤ reading m w' - reading m w := by
  obtain ⟨p,hp,_,_,h1,_,hg⟩ := grid_dipole hm he (show 0 ≤ d by linarith) hd1
  obtain ⟨q,hq,_,_,h2,hg',_⟩ := grid_dipole hm hf (show 0 ≤ d' by linarith) hd1'
  have hne : 1-d*drop e p ≠ 0 := by linarith
  have hne' : 1-d'*drop f q ≠ 0 := by linarith
  rw [reading,reading,grid_readout hp hne hw,grid_readout hq hne' hw',
    mul_assoc,product_code,mul_assoc,product_code,←sub_div]
  apply div_le_div_of_nonneg_right _ (scale_pos m).le
  have he' := code_pos m e
  have hf' := code_pos m f
  have h3 := mul_le_mul_of_nonneg_right (show d/(1-d*drop e p) ≤ 4 by linarith)
    (show 0 ≤ code m e by linarith)
  have h4 := mul_le_mul_of_nonneg_right (hd'.trans hg')
    (show 0 ≤ code m f by linarith)
  linarith only [h3,h4,he',code_order he h]

/-- One fixed signed transfer locates any single conductance reduction
between 10% and 100%. Each candidate may have a different loss.
The certified separation is the reciprocal of an explicit scale. -/
theorem signed_scalar {e f : Edge} {d d' : ℝ} {w w' : Field}
    (hm : 0 < m) (he : Good m e) (hf : Good m f) (hne : e ≠ f)
    (hd : 1/10 ≤ d) (hd1 : d ≤ 1) (hd' : 1/10 ≤ d') (hd1' : d' ≤ 1)
    (hw : Responds m e d (driveField m) w) (hw' : Responds m f d' (driveField m) w') :
    1 / scale m ≤ |reading m w - reading m w'| := by
  rcases ordered e f hne with h|h
  · rw [abs_sub_comm]
    exact (raw_lower hm he hf hd hd1 hd' hd1' hw hw' h).trans (le_abs_self _)
  · exact (raw_lower hm hf he hd' hd1' hd hd1 hw' hw h).trans (le_abs_self _)

#print axioms driveBudget
#print axioms pickupBudget
#print axioms scale_pos
#print axioms signed_scalar

end Grid.Single

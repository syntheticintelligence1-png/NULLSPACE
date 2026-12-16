import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer strip certificates for a finite set of defect and site hypotheses

A site has one closed strip per assigned witness direction. All offline
support bounds and the physical inclusion hypotheses appear explicitly.
-/

namespace Triage

variable {I K H : Type*} [Fintype I] [Fintype K]

def direction (w y : I → ℤ) : ℤ := ∑ i, w i * y i

noncomputable def projected (w : I → ℤ) (y : I → ℝ) : ℝ := ∑ i, (w i : ℝ) * y i

theorem cast_direction (w y : I → ℤ) :
    (direction w y : ℝ) = projected w (fun i => y i) := by
  simp [direction, projected, Int.cast_sum, Int.cast_mul]

theorem linear_direction (w : I → ℤ) (a : K → ℝ) (Y : K → I → ℤ) (e : I → ℝ) :
    projected w (fun i => (∑ k, a k * (Y k i : ℝ)) + e i) =
    (∑ k, a k * (direction w (Y k) : ℝ)) + projected w e := by
  simp only [cast_direction, projected, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Fintype.sum_congr
  intro k
  apply Fintype.sum_congr
  intro i
  ring

/-- Covers both coordinatewise bounded noise and conversion to integer ticks. -/
theorem peak_projection (w : I → ℤ) {e r : I → ℝ} (bound : ∀ i, |e i| ≤ r i) :
    |projected w e| ≤ ∑ i, |(w i : ℝ)| * r i := by
  unfold projected
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

/-- Dual Euclidean noise bound with outward upper bounds W and N. -/
theorem rms_projection (w : I → ℤ) {e : I → ℝ} {W N : ℝ}
    (hw : 0 ≤ W) (hn : 0 ≤ N)
    (ww : (∑ i, (w i : ℝ)^2) ≤ W^2) (ee : (∑ i, (e i)^2) ≤ N^2) :
    |projected w e| ≤ W * N := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hw hn)).mp
  rw [sq_abs, mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (w i : ℝ)) e).trans
    (mul_le_mul ww ee (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))

/-- Projection of the weighted component radii at the corners. -/
theorem corner_projection (w : I → ℤ) (a : K → ℝ) (E : K → I → ℤ) {e : I → ℝ}
    (bound : ∀ i, |e i| ≤ ∑ k, a k * (E k i : ℝ)) :
    |projected w e| ≤ ∑ k, a k * (direction (fun i => |w i|) (E k) : ℝ) := by
  apply (peak_projection w bound).trans
  simp only [cast_direction, projected, Int.cast_abs, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Fintype.sum_congr
  intro k
  apply Fintype.sum_congr
  intro i
  ring

structure Strip (I : Type*) where
  w : I → ℤ
  lo : ℤ
  hi : ℤ

def accepted (p : Strip I) (y : I → ℤ) : Bool :=
  decide (p.lo ≤ direction p.w y ∧ direction p.w y ≤ p.hi)

theorem accepted_of_support (p : Strip I) (y : I → ℤ)
    (a : K → ℝ) (V B : K → ℤ) (pos : ∀ k, 0 ≤ a k) (unit : ∑ k, a k = 1)
    (bounds : ∀ k, p.lo ≤ V k - B k ∧ V k + B k ≤ p.hi)
    (support : |(direction p.w y : ℝ) - ∑ k, a k * (V k : ℝ)| ≤
      ∑ k, a k * (B k : ℝ)) :
    accepted p y = true := by
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).mpr (bounds k).1) (pos k))
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).mpr (bounds k).2) (pos k))
  simp only [Int.cast_sub, Int.cast_add, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, unit, one_mul] at hl hu
  simp only [accepted, decide_eq_true_eq]
  have herr := abs_le.mp support
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> linarith only [hl, hu, herr.1, herr.2]

/-- A full strip model consists of a mixture of integer corner centers,
componentwise process error, and additional directional noise. The last term
can include one tick per coordinate and either peak or Euclidean noise. -/
structure StripModel (K : Type*) [Fintype K] (p : Strip I) (y : I → ℤ) where
  a : K → ℝ
  pos : ∀ k, 0 ≤ a k
  unit : ∑ k, a k = 1
  Y : K → I → ℤ
  E : K → I → ℤ
  e : I → ℝ
  n : I → ℝ
  A : K → ℤ
  mix : ∀ i, (y i : ℝ) = (∑ k, a k * (Y k i : ℝ)) + (e i + n i)
  process : ∀ i, |e i| ≤ ∑ k, a k * (E k i : ℝ)
  noise : |projected p.w n| ≤ ∑ k, a k * (A k : ℝ)
  bounds : ∀ k, let B := direction (fun i => |p.w i|) (E k) + A k
                p.lo ≤ direction p.w (Y k) - B ∧ direction p.w (Y k) + B ≤ p.hi

theorem strip_coverage {p : Strip I} {y : I → ℤ} (m : StripModel K p y) :
    accepted p y = true := by
  apply accepted_of_support p y m.a (fun k => direction p.w (m.Y k))
      (fun k => direction (fun i => |p.w i|) (m.E k) + m.A k) m.pos m.unit m.bounds
  have mix := funext m.mix
  rw [cast_direction p.w y, mix, linear_direction, add_sub_cancel_left]
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, projected]
  exact (abs_add_le ..).trans (add_le_add (corner_projection p.w m.a m.E m.process) m.noise)

def stripTest (book : H → List (Strip I)) (y : I → ℤ) (h : H) : Bool :=
  (book h).all (fun p => accepted p y)

def separated (book : H → List (Strip I)) (h j : H) : Prop :=
  ∃ p ∈ book h, ∃ q ∈ book j, p.w = q.w ∧ (p.hi < q.lo ∨ q.hi < p.lo)

theorem two_strips_incompatible {book : H → List (Strip I)} {h j : H} {y : I → ℤ}
    (sep : separated book h j) (hh : stripTest book y h = true)
    (hj : stripTest book y j = true) : False := by
  obtain ⟨p,hp,q,hq,hw,hs⟩ := sep
  have ha := List.all_eq_true.mp hh p hp
  have hb := List.all_eq_true.mp hj q hq
  simp only [accepted, decide_eq_true_eq, hw] at ha hb
  omega

/-- For any covered site, strict pairwise gaps against all other sites force
it to be the exact set of survivors, independent of the search for directions. -/
theorem strip_unique (K : Type*) [Fintype K] {book : H → List (Strip I)}
    {h : H} {y : I → ℤ} (coverage : ∀ p ∈ book h, Nonempty (StripModel K p y))
    (gaps : ∀ j, j ≠ h → separated book h j) :
    ∀ j, stripTest book y j = true ↔ j = h := by
  have hh : stripTest book y h = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨m⟩ := coverage p hp
    exact strip_coverage m
  intro j
  constructor
  · intro hj
    by_cases he : j = h
    · exact he
    · exact (two_strips_incompatible (gaps j he) hh hj).elim
  · rintro rfl
    exact hh

/-- Combine support of an analog error and a one-tick conversion error. -/
theorem converted_support (w : I → ℤ) (a : K → ℝ) (A : K → ℤ) (R : K → ℝ)
    (pos : ∀ k, 0 ≤ a k) (unit : ∑ k, a k = 1)
    {n round : I → ℝ} (digits : ∀ i, |round i| ≤ 1)
    (analog : |projected w n| ≤ ∑ k, a k * R k)
    (allowance : ∀ k, R k + (∑ i, |(w i : ℝ)|) ≤ (A k : ℝ)) :
    |projected w (fun i => n i + round i)| ≤ ∑ k, a k * (A k : ℝ) := by
  have hb := peak_projection w digits
  simp only [mul_one] at hb
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => mul_le_mul_of_nonneg_left (allowance k) (pos k))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, unit, one_mul] at ha
  have sm : projected w (fun i => n i + round i) = projected w n + projected w round := by
    simp only [projected, mul_add, Finset.sum_add_distrib]
  rw [sm]
  exact (abs_add_le ..).trans ((add_le_add analog hb).trans ha)

/-- The per-corner RMS allowances permit a single norm-bounded error on
the mixture. The analog error need not be independent across channels. -/
theorem rms_converted (w : I → ℤ) (a : K → ℝ) (A : K → ℤ) (N : K → ℝ) (W : ℝ)
    (pos : ∀ k, 0 ≤ a k) (unit : ∑ k, a k = 1)
    {n round : I → ℝ} (digits : ∀ i, |round i| ≤ 1)
    (wp : 0 ≤ W) (np : ∀ k, 0 ≤ N k)
    (ww : (∑ i, (w i : ℝ)^2) ≤ W^2)
    (ee : (∑ i, (n i)^2) ≤ (∑ k, a k * N k)^2)
    (allowance : ∀ k, W * N k + (∑ i, |(w i : ℝ)|) ≤ (A k : ℝ)) :
    |projected w (fun i => n i + round i)| ≤ ∑ k, a k * (A k : ℝ) := by
  apply converted_support w a A (fun k => W * N k) pos unit digits _ allowance
  apply (rms_projection w wp (Finset.sum_nonneg (fun k _ => mul_nonneg (pos k) (np k)))
    ww ee).trans
  rw [Finset.mul_sum]
  exact le_of_eq (Fintype.sum_congr _ _ fun k => mul_left_comm ..)

/-- Full-scale peak error with an additional conversion tick. -/
theorem peak_converted (w : I → ℤ) (a : K → ℝ) (A : K → ℤ) (N : ℝ)
    (pos : ∀ k, 0 ≤ a k) (unit : ∑ k, a k = 1)
    {n round : I → ℝ} (digits : ∀ i, |round i| ≤ 1)
    (err : ∀ i, |n i| ≤ N)
    (allowance : ∀ k, (∑ i, |(w i : ℝ)|) * N + (∑ i, |(w i : ℝ)|) ≤ (A k : ℝ)) :
    |projected w (fun i => n i + round i)| ≤ ∑ k, a k * (A k : ℝ) := by
  apply converted_support w a A (fun _ => (∑ i, |(w i : ℝ)|) * N) pos unit digits _ allowance
  rw [← Finset.sum_mul, unit, one_mul, Finset.sum_mul]
  exact peak_projection w err

/-- Site uncertainty can persist when every unlike class has been excluded. -/
theorem strip_class (K : Type*) [Fintype K] {L : Type*} (label : H → L)
    {book : H → List (Strip I)} {h : H} {y : I → ℤ}
    (coverage : ∀ p ∈ book h, Nonempty (StripModel K p y))
    (gaps : ∀ j, label j ≠ label h → separated book h j) :
    stripTest book y h = true ∧ ∀ j, stripTest book y j = true → label j = label h := by
  have hh : stripTest book y h = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨m⟩ := coverage p hp
    exact strip_coverage m
  refine ⟨hh,?_⟩
  intro j hj
  by_cases he : label j = label h
  · exact he
  · exact (two_strips_incompatible (gaps j he) hh hj).elim

/-- A stack probe's additive series term cancels on disjoint support.
This algebra assumes a single conducting node at each probe. -/
theorem series_cancellation (q drive z u : I → ℂ) (c : ℂ)
    (balanced : ∑ i, q i = 0) (passive : ∀ i, q i = 0 ∨ drive i = 0) :
    (∑ i, q i * (u i + z i * drive i + c)) = ∑ i, q i * u i := by
  have hz : ∀ i, q i * (z i * drive i) = 0 := by
    intro i
    rcases passive i with h | h <;> simp [h]
  simp only [mul_add, hz, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
    balanced, zero_mul]

/-- Signal bound used in the relative RMS calculation. If the clean signal
lies within a common corner mixture, its norm is bounded by the same
mixture of the center norms plus component-radius norms. -/
theorem mixture_norm (a : K → ℝ) (Y E : K → I → ℤ) (v : I → ℝ)
    (C R : K → ℝ) (pos : ∀ k, 0 ≤ a k) (cp : ∀ k, 0 ≤ C k) (rp : ∀ k, 0 ≤ R k)
    (cn : ∀ k, (∑ i, (Y k i : ℝ)^2) ≤ (C k)^2)
    (rn : ∀ k, (∑ i, (E k i : ℝ)^2) ≤ (R k)^2)
    (box : ∀ i, |v i - ∑ k, a k * (Y k i : ℝ)| ≤ ∑ k, a k * (E k i : ℝ)) :
    Real.sqrt (∑ i, (v i)^2) ≤ ∑ k, a k * (C k + R k) := by
  let V := Real.sqrt (∑ i, (v i)^2)
  have vp : 0 ≤ V := Real.sqrt_nonneg _
  have vn : (∑ i, (v i)^2) ≤ V^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).ge
  have coord : ∀ i, |v i| ≤ ∑ k, a k * (|(Y k i : ℝ)| + (E k i : ℝ)) := by
    intro i
    have h := abs_add_le (v i - ∑ k, a k * (Y k i : ℝ)) (∑ k, a k * (Y k i : ℝ))
    rw [sub_add_cancel] at h
    apply (h.trans (add_le_add (box i) (Finset.abs_sum_le_sum_abs ..))).trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (pos k), mul_add, add_comm]
  have vv : (∑ i, |v i|^2) ≤ V^2 := by simpa only [sq_abs] using vn
  have dot : ∀ (w : I → ℤ) (W : ℝ), 0 ≤ W → (∑ i, (w i : ℝ)^2) ≤ W^2 →
      (∑ i, (w i : ℝ) * |v i|) ≤ W * V := by
    intro w W hw hw2
    exact (le_abs_self _).trans (rms_projection w hw vp hw2 vv)
  have main : V * V ≤ (∑ k, a k * (C k + R k)) * V := by
    rw [← sq, show V^2 = ∑ i, (v i)^2 from Real.sq_sqrt
      (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc
      _ ≤ ∑ i, (∑ k, a k * (|(Y k i : ℝ)| + (E k i : ℝ))) * |v i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (coord i) (abs_nonneg _)
      _ ≤ _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro k _
        have hY := dot (fun i => |Y k i|) (C k) (cp k) (by
          simp only [Int.cast_abs, sq_abs]
          exact cn k)
        simp only [Int.cast_abs] at hY
        have hE := dot (E k) (R k) (rp k) (rn k)
        simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add hY hE) (pos k)
  rcases vp.eq_or_lt with hv|hv
  · change V ≤ _
    rw [← hv]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (pos k) (add_nonneg (cp k) (rp k))
  · exact le_of_mul_le_mul_right main hv

end Triage

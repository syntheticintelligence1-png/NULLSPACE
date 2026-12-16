import Vertices
import Patches

/-! Signed low-frequency channel for the two interior masks.
All decimal literals stand for exact rationals. -/
namespace Wave

theorem physical_ratio {z q : ℂ} (model : ‖q‖ ≤ 2.48)
    (residual : ‖z-q‖ ≤ 0.045) : ‖z‖ ≤ 2.525 := by
  linarith only [model,magnitude residual]

/-- Each of the two velocity errors is relative to the magnitude of
the same transmitted velocity Y. No implicit absolute floor is used. -/
theorem ratio_meter {x X y Y z : ℂ} (nominal : X = Y*z)
    (signal : ‖x-X‖ ≤ 0.012*‖Y‖) (reference : ‖y-Y‖ ≤ 0.012*‖Y‖)
    (transmitted : Y ≠ 0) (ratio : ‖z‖ ≤ 2.525) :
    y ≠ 0 ∧ ‖x/y-z‖ < 0.043 := by
  have pos := norm_pos_iff.mpr transmitted
  have clear : 0.012*‖Y‖ < ‖Y‖ := by linarith only [pos]
  obtain ⟨nz,h⟩ := slow_ratio nominal signal reference le_rfl clear
  refine ⟨nz,h.trans_lt ((div_lt_iff₀ (sub_pos.mpr clear)).mpr ?_)⟩
  linarith only [pos,mul_le_mul_of_nonneg_left ratio pos.le]

theorem ratio_budget {x X y Y z q : ℂ} {reported : ℝ}
    (model : ‖q‖ ≤ 2.48) (residual : ‖z-q‖ ≤ 0.045)
    (nominal : X = Y*z) (transmitted : Y ≠ 0)
    (signal : ‖x-X‖ ≤ 0.012*‖Y‖) (reference : ‖y-Y‖ ≤ 0.012*‖Y‖)
    (rounding : |reported - (x/y).re| ≤ 0.001) :
    y ≠ 0 ∧ |reported-q.re| ≤ 0.090 := by
  have phys := physical_ratio model residual
  obtain ⟨nz,h⟩ := ratio_meter nominal signal reference transmitted phys
  have raw : |(x/y).re-q.re| ≤ ‖x/y-q‖ := Complex.abs_re_le_norm (x/y-q)
  refine ⟨nz,?_⟩
  linarith only [abs_sub_le reported (x/y).re q.re,rounding,raw,triangle (x/y) z q,h,residual]

theorem eleven_bound {x y : ℝ} (ideal : -2.477 ≤ x ∧ x ≤ -1.452)
    (receiver : |y-x| ≤ 0.090) :
    -2.567 ≤ y ∧ y ≤ -1.362 ∧ y < -1.33 := by
  obtain ⟨hl,hh⟩ := abs_le.mp receiver
  constructor
  · linarith only [ideal.1,hl]
  · constructor <;> linarith only [ideal.2,hh]

theorem thirteen_bound {x y : ℝ} (ideal : -1.210 ≤ x ∧ x ≤ -0.560)
    (receiver : |y-x| ≤ 0.090) :
    -1.300 ≤ y ∧ y ≤ -0.470 ∧ -1.33 < y := by
  obtain ⟨hl,hh⟩ := abs_le.mp receiver
  constructor
  · linarith only [ideal.1,hl]
  · exact ⟨by linarith only [ideal.2,hh],by linarith only [ideal.1,hl]⟩

theorem mask_gap {x₁ x₂ y₁ y₂ : ℝ} (one : -2.477 ≤ x₁ ∧ x₁ ≤ -1.452)
    (two : -1.210 ≤ x₂ ∧ x₂ ≤ -0.560)
    (readOne : |y₁-x₁| ≤ 0.090) (readTwo : |y₂-x₂| ≤ 0.090) :
    y₁ < -1.33 ∧ -1.33 < y₂ ∧ 0.062 ≤ y₂-y₁ := by
  have h := eleven_bound one readOne
  have k := thirteen_bound two readTwo
  exact ⟨h.2.2,k.2.2,by linarith only [h.2.1,k.1]⟩

/-- First contact of the two nearest endpoints under one common radius. -/
theorem slow_first_touch {r : ℝ} :
    (∃ y : ℝ, |y-(-1.452)| ≤ r ∧ |y-(-1.210)| ≤ r) ↔ 0.121 ≤ r := by
  constructor
  · rintro ⟨y,m,n⟩
    linarith only [(abs_le.mp m).2,(abs_le.mp n).1]
  · intro h
    exact ⟨-1.331,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Wave

namespace Wave

/-- A witness for the signed observation in integer millionths. The
two vertex obligations are independently checkable at every corner. -/
structure SignedTrace (low high : ℝ) where
  blocks : List (Choices ABCD)
  load : ℂ
  bound : ‖load‖ ≤ 1/40
  realCheck : AtVertices blocks (fun P =>
     low ≤ (P 1 1).re - ‖P 1 0‖*(1/40) ∧ (P 1 1).re + ‖P 1 0‖*(1/40) ≤ high)
  modulusCheck : AtVertices blocks (fun P => ‖P 1 1‖ + ‖P 1 0‖*(1/40) ≤ 2.48)
  z : ℂ
  residual : ‖z-(blockProduct blocks 1 1 + blockProduct blocks 1 0 * load)‖ ≤ 0.045
  X : ℂ
  Y : ℂ
  x : ℂ
  y : ℂ
  nominal : X = Y*z
  transmitted : Y ≠ 0
  signal : ‖x-X‖ ≤ 0.012*‖Y‖
  reference : ‖y-Y‖ ≤ 0.012*‖Y‖
  n : ℤ
  rounding : |(n:ℝ)/1000000 - (x/y).re| ≤ 0.001

theorem signed_path {low high : ℝ} (t : SignedTrace low high) :
    t.y ≠ 0 ∧ low-0.090 ≤ (t.n:ℝ)/1000000 ∧ (t.n:ℝ)/1000000 ≤ high+0.090 := by
  have g := loaded_vertices t.blocks t.bound t.realCheck
  rw [slow_probe_value] at g
  have h := loaded_modulus t.blocks t.bound (by norm_num : (0:ℝ) ≤ 2.48) t.modulusCheck
  obtain ⟨nz,err⟩ := ratio_budget h t.residual t.nominal t.transmitted t.signal
    t.reference t.rounding
  obtain ⟨a,b⟩ := abs_le.mp err
  exact ⟨nz,by linarith only [g.1,a],by linarith only [g.2,b]⟩

theorem signed_eleven (t : SignedTrace (-2.477) (-1.452)) :
    -2567000 ≤ t.n ∧ t.n ≤ -1362000 := by
  obtain ⟨_,a,b⟩ := signed_path t
  have low : ((-2567000:ℤ):ℝ) ≤ t.n := by norm_num; linarith only [a]
  have high : (t.n:ℝ) ≤ ((-1362000:ℤ):ℝ) := by norm_num; linarith only [b]
  exact ⟨Int.cast_le.mp low,Int.cast_le.mp high⟩

theorem signed_thirteen (t : SignedTrace (-1.210) (-0.560)) :
    -1300000 ≤ t.n ∧ t.n ≤ -470000 := by
  obtain ⟨_,a,b⟩ := signed_path t
  have low : ((-1300000:ℤ):ℝ) ≤ t.n := by norm_num; linarith only [a]
  have high : (t.n:ℝ) ≤ ((-470000:ℤ):ℝ) := by norm_num; linarith only [b]
  exact ⟨Int.cast_le.mp low,Int.cast_le.mp high⟩

theorem signed_separation (a : SignedTrace (-2.477) (-1.452))
    (b : SignedTrace (-1.210) (-0.560)) :
    a.n < -1330000 ∧ -1330000 < b.n ∧ 62000 ≤ b.n-a.n := by
  have h := (signed_eleven a).2
  have k := (signed_thirteen b).1
  omega

end Wave

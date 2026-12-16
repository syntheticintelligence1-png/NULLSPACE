import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact enclosure by slow-tone block vertices

A block is any finite convex mixture with real weights. The ambient
algebra may be noncommutative. All products preserve the list order.
-/
namespace Wave

structure Choices (M : Type*) where
  size : Nat
  vertex : Fin size → M
  weight : Fin size → ℝ
  positive : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

variable {M : Type*} [Ring M] [Algebra ℝ M]

noncomputable def mix (b : Choices M) : M :=
  ∑ i, b.weight i • b.vertex i

noncomputable def blockProduct (blocks : List (Choices M)) : M :=
  (blocks.map mix).prod

def AtVertices : List (Choices M) → (M → Prop) → Prop
  | [], test => test 1
  | b :: bs, test => ∀ i, AtVertices bs (fun z => test (b.vertex i * z))

omit [Ring M] [Algebra ℝ M] in
theorem weighted_bounds (b : Choices M) {low high : ℝ} (x : Fin b.size → ℝ)
    (vertex : ∀ i, low ≤ x i ∧ x i ≤ high) :
    low ≤ ∑ i, b.weight i * x i ∧ ∑ i, b.weight i * x i ≤ high := by
  constructor
  · calc
      low = (∑ i, b.weight i) * low := by rw [b.normalized,one_mul]
      _ = ∑ i, b.weight i * low := Finset.sum_mul .. 
      _ ≤ _ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (vertex i).1 (b.positive i))
  · calc
      _ ≤ ∑ i, b.weight i * high := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (vertex i).2 (b.positive i))
      _ = (∑ i, b.weight i) * high := (Finset.sum_mul ..).symm
      _ = high := by rw [b.normalized,one_mul]

theorem mix_product (b : Choices M) (z : M) (probe : M →ₗ[ℝ] ℝ) :
    probe (mix b * z) = ∑ i, b.weight i * probe (b.vertex i * z) := by
  rw [mix,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [smul_mul_assoc,map_smul,smul_eq_mul]

/-- Each coordinate in the matrix product appears linearly. An arbitrary
real linear measurement of that product obeys all common vertex bounds. -/
theorem product_vertices (bs : List (Choices M)) (probe : M →ₗ[ℝ] ℝ)
    {low high : ℝ}
    (checks : AtVertices bs (fun z => low ≤ probe z ∧ probe z ≤ high)) :
    low ≤ probe (blockProduct bs) ∧ probe (blockProduct bs) ≤ high := by
  induction bs generalizing probe with
  | nil => exact checks
  | cons b bs ih =>
    have bounds : ∀ i, low ≤ probe (b.vertex i * blockProduct bs) ∧
        probe (b.vertex i * blockProduct bs) ≤ high := by
      intro i
      let p := probe.comp (LinearMap.mulLeft ℝ (b.vertex i))
      exact ih p (checks i)
    change low ≤ probe (mix b * blockProduct bs) ∧ probe (mix b * blockProduct bs) ≤ high
    rw [mix_product]
    exact weighted_bounds b _ bounds

omit [Algebra ℝ M] in
theorem block_remainder (S E U e : M) :
    (S+E)*(U+e) = S*U + (E*U + (S+E)*e) := by
  rw [mul_add,add_mul,add_assoc]

noncomputable def segment (A B : M) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Choices M where
  size := 2
  vertex := fun i => if i = 0 then A else B
  weight := fun i => if i = 0 then 1-t else t
  positive := by intro i; split; exact sub_nonneg.mpr hi; exact lo
  normalized := by rw [Fin.sum_univ_two]; simp

theorem segment_mix (A B : M) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    mix (segment A B t lo hi) = (1-t) • A + t • B := by
  simp [mix,segment,Fin.sum_univ_two]

/-- A fixed residual E need not be interpolated or known. It may be
chosen anew for each actual stack provided the endpoints with that
same E are included in the verified endpoint boxes. -/
theorem affine_endpoints (A B E : M) {l u x : ℝ} (left : l ≤ x) (right : x ≤ u) :
    ∃ t : ℝ, ∃ lo : 0 ≤ t, ∃ hi : t ≤ 1,
      mix (segment (A+l • B+E) (A+u • B+E) t lo hi) = A+x • B+E := by
  by_cases h : l = u
  · have hx : x = l := by linarith
    exact ⟨0,le_rfl,zero_le_one,by rw [segment_mix,hx]; simp⟩
  have p : 0 < u-l := sub_pos.mpr (lt_of_le_of_ne (left.trans right) h)
  let t := (x-l)/(u-l)
  have lo : 0 ≤ t := div_nonneg (sub_nonneg.mpr left) p.le
  have hi : t ≤ 1 := (div_le_one p).mpr (by linarith)
  have ht : (1-t)*l + t*u = x := by
    have eq : t*(u-l) = x-l := div_mul_cancel₀ _ p.ne'
    linarith only [eq]
  refine ⟨t,lo,hi,?_⟩
  rw [segment_mix, smul_add,smul_add,smul_add t,smul_add t,smul_smul,smul_smul]
  have collapse (z : M) : (1-t) • z + t • z = z := by
    rw [← add_smul,sub_add_cancel,one_smul]
  calc
    _ = ((1-t) • A + t • A) + (((1-t)*l) • B + (t*u) • B) +
        ((1-t) • E + t • E) := by rw [add_add_add_comm,add_add_add_comm ((1-t) • A)]
    _ = _ := by rw [collapse A,collapse E,←add_smul,ht]

end Wave

namespace Wave
abbrev ABCD := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def slowProbe (z : ℂ) : ABCD →ₗ[ℝ] ℝ :=
  Complex.reLm.comp
    (Matrix.entryLinearMap ℝ ℂ (1 : Fin 2) (1 : Fin 2) +
      (LinearMap.mulRight ℝ z).comp (Matrix.entryLinearMap ℝ ℂ (1 : Fin 2) (0 : Fin 2)))

theorem slow_probe_value (z : ℂ) (P : ABCD) :
    slowProbe z P = (P 1 1 + P 1 0 * z).re := rfl

theorem load_vertex (P : ABCD) {z : ℂ} {κ low high : ℝ}
    (load : ‖z‖ ≤ κ)
    (test : low ≤ (P 1 1).re - ‖P 1 0‖*κ ∧ (P 1 1).re + ‖P 1 0‖*κ ≤ high) :
    low ≤ slowProbe z P ∧ slowProbe z P ≤ high := by
  have h : |(P 1 0*z).re| ≤ ‖P 1 0‖*κ := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left load (norm_nonneg _)
  rw [slow_probe_value, Complex.add_re]
  exact ⟨by linarith only [test.1,(abs_le.mp h).1],
    by linarith only [test.2,(abs_le.mp h).2]⟩

theorem vertices_mono {blocks : List (Choices ABCD)} {p q : ABCD → Prop}
    (implication : ∀ x, p x → q x)
    (checks : AtVertices blocks p) : AtVertices blocks q := by
  induction blocks generalizing p q with
  | nil => exact implication _ checks
  | cons b bs ih =>
    intro i
    exact ih (fun x => implication (b.vertex i*x)) (checks i)

/-- The receiver sees the real part of D + Cz. The same load z is
fixed before taking the convex combination. Its phase can be arbitrary. -/
theorem loaded_vertices (blocks : List (Choices ABCD)) {low high κ : ℝ} {z : ℂ}
    (load : ‖z‖ ≤ κ)
    (checks : AtVertices blocks (fun P =>
      low ≤ (P 1 1).re - ‖P 1 0‖*κ ∧ (P 1 1).re + ‖P 1 0‖*κ ≤ high)) :
    low ≤ slowProbe z (blockProduct blocks) ∧ slowProbe z (blockProduct blocks) ≤ high :=
  product_vertices blocks (slowProbe z) (vertices_mono (fun P => load_vertex P load) checks)

end Wave

namespace Wave
open scoped ComplexConjugate

/-- A norm bound transfers by testing against the conjugate of the
output. No lower bound on the output magnitude is needed. -/
theorem complex_vertices (blocks : List (Choices ABCD)) (probe : ABCD →ₗ[ℝ] ℂ)
    {R : ℝ} (positive : 0 ≤ R)
    (checks : AtVertices blocks (fun P => ‖probe P‖ ≤ R)) :
    ‖probe (blockProduct blocks)‖ ≤ R := by
  let y := probe (blockProduct blocks)
  let L := Complex.reLm.comp ((LinearMap.mulRight ℝ (conj y)).comp probe)
  have bounds : AtVertices blocks (fun x =>
      -(R*‖y‖) ≤ L x ∧ L x ≤ R*‖y‖) := by
    apply vertices_mono _ checks
    intro x hx
    apply abs_le.mp
    change |(probe x * conj y).re| ≤ R*‖y‖
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h : (y*conj y).re ≤ R*‖y‖ := (product_vertices blocks L bounds).2
  rw [Complex.mul_conj,Complex.ofReal_re,←Complex.sq_norm,sq] at h
  change ‖y‖ ≤ R
  by_cases hy : y = 0
  · rwa [hy,norm_zero]
  · exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hy)

theorem loaded_modulus (blocks : List (Choices ABCD)) {κ R : ℝ} {z : ℂ}
    (load : ‖z‖ ≤ κ) (positive : 0 ≤ R)
    (checks : AtVertices blocks (fun P => ‖P 1 1‖ + ‖P 1 0‖*κ ≤ R)) :
    ‖blockProduct blocks 1 1 + blockProduct blocks 1 0 * z‖ ≤ R := by
  let probe : ABCD →ₗ[ℝ] ℂ := Matrix.entryLinearMap ℝ ℂ (1 : Fin 2) (1 : Fin 2) +
      (LinearMap.mulRight ℝ z).comp (Matrix.entryLinearMap ℝ ℂ (1 : Fin 2) (0 : Fin 2))
  apply complex_vertices blocks probe positive
  apply vertices_mono _ checks
  intro P h
  change ‖P 1 1 + P 1 0 * z‖ ≤ R
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left load (norm_nonneg _))).trans h

end Wave

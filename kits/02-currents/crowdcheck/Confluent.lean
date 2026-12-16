import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Confluent cancellation for the crowding witness

At K distinct real nodes a linear combination of values and first derivatives
can cancel the monomials up to degree 2K-2, with response 1 at degree 2K-1.
For K at least two the value coefficients cannot all vanish.
-/
noncomputable section
namespace Crowding
variable {K : ℕ}
abbrev Pair (K : ℕ) := (Fin K → ℝ) × (Fin K → ℝ)

def mono (n : ℕ) (a : ℝ) : ℝ := n * a^(n-1)

def sample (x : Fin K → ℝ) (c : Pair K) (n : ℕ) : ℝ :=
  ∑ j, (c.1 j * x j ^ n + c.2 j * mono n (x j))

def moments (x : Fin K → ℝ) (N : ℕ) : Pair K →ₗ[ℝ] (Fin N → ℝ) where
  toFun c n := sample x c n.val
  map_add' u v := by
    funext n
    change sample x (u+v) n.val = sample x u n.val + sample x v n.val
    unfold sample
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' t u := by
    funext n
    change sample x (t • u) n.val = t * sample x u n.val
    unfold sample
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring

/-- Multiplying the test polynomial by X-a changes both sets of weights. -/
def shift (x : Fin K → ℝ) (a : ℝ) (c : Pair K) : Pair K :=
  (fun j => c.1 j * (x j - a) + c.2 j, fun j => c.2 j * (x j - a))

lemma mono_succ (n : ℕ) (a : ℝ) : mono (n+1) a = a^n + a * mono n a := by
  cases n with
  | zero => simp [mono]
  | succ n =>
    simp only [mono, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

lemma shift_sample (x : Fin K → ℝ) (a : ℝ) (c : Pair K) (n : ℕ) :
    sample x (shift x a c) n = sample x c (n+1) - a * sample x c n := by
  unfold sample
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mono_succ, pow_succ]
  unfold shift
  dsimp
  ring

lemma shift_zero (x : Fin K → ℝ) (a : ℝ) (c : Pair K) (N : ℕ)
    (h : ∀ n < N+1, sample x c n = 0) :
    ∀ n < N, sample x (shift x a c) n = 0 := by
  intro n hn
  rw [shift_sample, h (n+1) (by omega), h n (by omega), mul_zero, sub_zero]

/-- Standard powers separate value weights on a finite set. -/
lemma power_unique (x : Fin K → ℝ) (hx : Function.Injective x) (s : Finset (Fin K))
    (v : Fin K → ℝ) (hs : ∀ j ∉ s, v j = 0)
    (h : ∀ n < s.card, ∑ j, v j * x j ^ n = 0) : ∀ j, v j = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => exact fun j => hs j (by simp)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi] at h
    have haux : ∀ j, v j * (x j - x i) = 0 := by
      apply ih (fun j => v j * (x j - x i))
      · intro j hj
        by_cases e : j = i
        · simp [e]
        · rw [hs j (by simp [e, hj]), zero_mul]
      intro n hn
      calc
        _ = (∑ j, v j * x j ^ (n+1)) - x i * ∑ j, v j * x j ^ n := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_succ]
          ring
        _ = 0 := by rw [h (n+1) (by omega), h n (by omega), mul_zero, sub_zero]
    have hout : ∀ j, j ≠ i → v j = 0 := by
      intro j hj
      exact (mul_eq_zero.mp (haux j)).resolve_right (sub_ne_zero.mpr (hx.ne hj))
    have he := h 0 (by omega)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hout j hj, zero_mul])
      (by simp), pow_zero, mul_one] at he
    intro j
    by_cases hj : j = i
    · exact hj.symm ▸ he
    · exact hout j hj

/-- A double shift removes both coefficients at one node. -/
lemma confluent_unique (x : Fin K → ℝ) (hx : Function.Injective x) (s : Finset (Fin K))
    (c : Pair K) (hs : ∀ j ∉ s, c.1 j = 0 ∧ c.2 j = 0)
    (h : ∀ n < 2*s.card, sample x c n = 0) : ∀ j, c.1 j = 0 ∧ c.2 j = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => exact fun j => hs j (by simp)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi] at h
    let d := shift x (x i) (shift x (x i) c)
    have haux : ∀ j, d.1 j = 0 ∧ d.2 j = 0 := by
      apply ih d
      · intro j hj
        by_cases e : j = i
        · simp [d, shift, e]
        · obtain ⟨ha,hb⟩ := hs j (by simp [e,hj])
          simp [d, shift, ha, hb]
      apply shift_zero
      apply shift_zero
      exact fun n hn => h n (by omega)
    have hout : ∀ j, j ≠ i → c.1 j = 0 ∧ c.2 j = 0 := by
      intro j hj
      obtain ⟨ha,hb⟩ := haux j
      simp only [d, shift] at ha hb
      have hdiff := sub_ne_zero.mpr (hx.ne hj)
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hdiff)).resolve_right hdiff
      rw [hz, add_zero, zero_mul, add_zero] at ha
      exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hdiff)).resolve_right hdiff, hz⟩
    have he : ∀ n < 2, c.1 i * (x i)^n + c.2 i * mono n (x i) = 0 := by
      intro n hn
      have h' := h n (by omega)
      unfold sample at h'
      rw [Finset.sum_eq_single i _ (by simp)] at h'
      · exact h'
      intro j _ hj
      simp [(hout j hj).1, (hout j hj).2]
    have hv := he 0 (by omega)
    simp [mono] at hv
    have hd := he 1 (by omega)
    simp [mono, hv] at hd
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨hv, hd⟩
    · exact hout j hj

/-- The first 2K moments determine all 2K coefficients. -/
theorem moments_injective (x : Fin K → ℝ) (hx : Function.Injective x) :
    Function.Injective (moments x (2*K)) := by
  intro u v h
  have hzero : moments x (2*K) (u-v) = 0 := by rw [map_sub, h, sub_self]
  have hs : ∀ j, (u-v).1 j = 0 ∧ (u-v).2 j = 0 := by
    apply confluent_unique x hx Finset.univ (u-v) (by simp)
    rw [Finset.card_univ, Fintype.card_fin]
    intro n hn
    exact congrFun hzero ⟨n, hn⟩
  apply sub_eq_zero.mp
  exact Prod.ext (funext fun j => (hs j).1) (funext fun j => (hs j).2)

/-- Dimension counting gives a nonzero pair annihilating the lower moments. -/
lemma kernel_exists (hK : 0 < K) (x : Fin K → ℝ) :
    ∃ c : Pair K, c ≠ 0 ∧ moments x (2*K-1) c = 0 := by
  have h : ¬Function.Injective (moments x (2*K-1)) := by
    intro hinj
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Pair, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  obtain ⟨u,v,hval,hne⟩ := Function.not_injective_iff.mp h
  exact ⟨u-v, sub_ne_zero.mpr hne, by rw [map_sub, hval, sub_self]⟩

/-- When K is at least two, a nonzero kernel pair changes some value weight. -/
lemma value_nonzero (hK : 2 ≤ K) (x : Fin K → ℝ) (hx : Function.Injective x)
    (c : Pair K) (hne : c ≠ 0) (hc : moments x (2*K-1) c = 0) :
    ∃ j, c.1 j ≠ 0 := by
  by_contra hv
  have hw : ∀ j, c.1 j = 0 := by
    intro j
    by_contra hj
    exact hv ⟨j, hj⟩
  have hd : ∀ j, c.2 j = 0 := by
    apply power_unique x hx Finset.univ c.2 (by simp)
    rw [Finset.card_univ, Fintype.card_fin]
    intro n hn
    have hz : sample x c (n+1) = 0 := congrFun hc ⟨n+1, by omega⟩
    have hs : ((n+1 : ℕ) : ℝ) * ∑ j, c.2 j * x j ^ n = 0 := by
      rw [← hz]
      unfold sample
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hw, zero_mul, zero_add, mono, Nat.add_sub_cancel]
      ring
    exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  exact hne (Prod.ext (funext hw) (funext hd))

/-- Sharp cancellation, with top moment normalized to one. -/
theorem sharp_witness (hK : 2 ≤ K) (x : Fin K → ℝ) (hx : Function.Injective x) :
    ∃ w v : Fin K → ℝ, (∃ j, w j ≠ 0) ∧
      (∀ n < 2*K-1, ∑ j, (w j * x j ^ n + v j * (n : ℝ) * x j ^ (n-1)) = 0) ∧
      ∑ j, (w j * x j ^ (2*K-1) +
        v j * ((2*K-1 : ℕ) : ℝ) * x j ^ (2*K-1-1)) = 1 := by
  obtain ⟨c, hne, hc⟩ := kernel_exists (by omega) x
  have low : ∀ n < 2*K-1, sample x c n = 0 :=
    fun n hn => congrFun hc ⟨n,hn⟩
  let t := sample x c (2*K-1)
  have ht : t ≠ 0 := by
    intro he
    apply hne
    apply moments_injective x hx
    rw [map_zero]
    funext n
    change sample x c n.val = 0
    by_cases hn : n.val = 2*K-1
    · rw [hn]
      exact he
    · exact low n.val (by omega)
  let d := t⁻¹ • c
  have hd : d ≠ 0 := smul_ne_zero (inv_ne_zero ht) hne
  have hd0 : moments x (2*K-1) d = 0 := by
    rw [show d = t⁻¹ • c from rfl, map_smul, hc, smul_zero]
  refine ⟨d.1, d.2, value_nonzero hK x hx d hd hd0, ?_, ?_⟩
  · intro n hn
    have hs : sample x d n = 0 := congrFun hd0 ⟨n,hn⟩
    simpa only [sample, mono, mul_assoc] using hs
  · have hs : sample x d (2*K-1) = 1 := by
      let m := moments x (2*K)
      let z : Fin (2*K) := ⟨2*K-1, by omega⟩
      change m (t⁻¹ • c) z = 1
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ ht
    simpa only [sample, mono, mul_assoc] using hs

/-- Integer nodes j = 0,...,K-1 used in the equally spaced cluster. -/
theorem integer_nodes (hK : 2 ≤ K) :
    ∃ w v : Fin K → ℝ, (∃ j, w j ≠ 0) ∧
      (∀ n < 2*K-1, ∑ j, (w j * (j.val : ℝ) ^ n +
        v j * (n : ℝ) * (j.val : ℝ) ^ (n-1)) = 0) ∧
      ∑ j, (w j * (j.val : ℝ) ^ (2*K-1) +
        v j * ((2*K-1 : ℕ) : ℝ) * (j.val : ℝ) ^ (2*K-1-1)) = 1 := by
  apply sharp_witness hK (fun j => (j.val : ℝ))
  exact fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- Dilating the nodes requires dilating the derivative weights by the same factor. -/
theorem scale_sample (x : Fin K → ℝ) (c : Pair K) (n : ℕ) (t : ℝ) :
    sample (fun j => t * x j) (c.1, fun j => t * c.2 j) n =
      t^n * sample x c n := by
  unfold sample
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases n with
  | zero => simp [mono]
  | succ n =>
    simp only [mono, Nat.add_sub_cancel, mul_pow, pow_succ]
    ring

/-- Monomial cancellation suffices for any polynomial given by its coefficients. -/
theorem polynomial_zero (x : Fin K → ℝ) (c : Pair K) {N : ℕ}
    (hc : moments x N c = 0) (p : Fin N → ℝ) :
    ∑ j, (c.1 j * (∑ n, p n * x j ^ n.val) +
          c.2 j * (∑ n, p n * mono n.val (x j))) = 0 := by
  calc
    _ = ∑ n, p n * sample x c n.val := by
      unfold sample
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      have h : sample x c n.val = 0 := congrFun hc n
      rw [h, mul_zero]

/-- If both the values and the first derivatives have error at most r
from a polynomial of degree less than N, only the remainder contributes. -/
theorem residual_bound (x : Fin K → ℝ) (c : Pair K) {N : ℕ}
    (hc : moments x N c = 0) (p : Fin N → ℝ) (u v : Fin K → ℝ) (r : ℝ)
    (hu : ∀ j, |u j - (∑ n, p n * x j ^ n.val)| ≤ r)
    (hv : ∀ j, |v j - (∑ n, p n * mono n.val (x j))| ≤ r) :
    |∑ j, (c.1 j * u j + c.2 j * v j)| ≤
      (∑ j, (|c.1 j| + |c.2 j|)) * r := by
  rw [← sub_zero (∑ j, (c.1 j * u j + c.2 j * v j)), ← polynomial_zero x c hc p,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))

end Crowding

#print axioms Crowding.moments_injective
#print axioms Crowding.sharp_witness
#print axioms Crowding.integer_nodes
#print axioms Crowding.scale_sample
#print axioms Crowding.polynomial_zero
#print axioms Crowding.residual_bound

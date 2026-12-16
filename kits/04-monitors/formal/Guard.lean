import Fields
import Completeness

/-!
# Isolation guard

The real inner product can encode a continuum current-density trial and
voltage gradient, including contact and access regions. The resistance
budget applies to the full path in the tested configuration.
-/
namespace Industrial
open scoped InnerProductSpace

theorem test_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i v : E) {Δ P R : ℝ} (trial : Δ = ⟪i,v⟫_ℝ)
    (flow : ‖i‖^2 ≤ R) (diss : ‖v‖^2 ≤ P) : Δ^2 ≤ P * R := by
  rw [trial,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm i v) 2).trans ?_
  rw [mul_pow, mul_comm P]
  exact mul_le_mul flow diss (sq_nonneg _) ((sq_nonneg _).trans flow)

/-- Discrete path version with resistance factors a and scaled drop b. -/
theorem wire_path {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    {Δ P R : ℝ} (voltage : Δ = ∑ e, a e * b e)
    (flow : ∑ e, a e ^ 2 ≤ R) (diss : ∑ e, b e ^ 2 ≤ P) :
    Δ^2 ≤ P * R := by
  have h : 0 ≤ ∑ e, b e ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have g : 0 ≤ ∑ e, a e ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [voltage,mul_comm P]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans (mul_le_mul flow diss h (g.trans flow))

theorem guard_detects {meas P η θ Δ R Rmax : ℝ}
    (path : Δ^2 ≤ P * R) (positive : 0 < R) (short : R ≤ Rmax)
    (meter : |meas-P| ≤ η) (cut : η ≤ θ)
    (margin : (θ + η) * Rmax < Δ^2) : θ < meas := by
  have good := (abs_nonneg _).trans meter
  have low := (abs_le.mp meter).1
  by_contra! missed
  have bound := mul_le_mul (by linarith only [low,missed] : P ≤ θ + η)
    short positive.le (add_nonneg (good.trans cut) good)
  exact (not_lt_of_ge (path.trans bound)) margin

theorem guard_clear {meas P η θ leakage : ℝ}
    (meter : |meas-P| ≤ η) (clean : P ≤ leakage) (floor : leakage + η ≤ θ) :
    meas ≤ θ := by
  linarith only [(abs_le.mp meter).2,clean,floor]

/-- Necessity in the single-resistor model, including equality at the cut. -/
theorem guard_sharp {θ η R Δ : ℝ} (p : 0 < R) (h : 0 ≤ η) (cut : η ≤ θ) :
    (∀ P meas : ℝ, Δ^2 ≤ P * R → |meas-P| ≤ η → θ < meas) ↔
      (θ+η)*R < Δ^2 := by
  constructor
  · intro pass
    have meter : |(Δ^2/R-η) - Δ^2/R| ≤ η := by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg h]
    have eq : Δ^2 ≤ Δ^2/R * R := by rw [div_mul_cancel₀ _ p.ne']
    have ht := pass _ _ eq meter
    exact (lt_div_iff₀ p).mp (by linarith only [ht] : θ+η < Δ^2/R)
  · intro m P meas path meter
    exact guard_detects path p le_rfl meter cut m
/-- Number of binary voltage partitions needed to split every pair. -/
theorem partitions (n k : Nat) :
    (∃ c : Fin n → Fin k → Bool, Function.Injective c) ↔ n ≤ 2^k := by
  constructor
  · rintro ⟨c,h⟩
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective c h
  · intro h
    have p : Fintype.card (Fin n) ≤ Fintype.card (Fin k → Bool) := by
      simpa [Fintype.card_fun] using h
    obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le p
    exact ⟨c,c.injective⟩

theorem detects_pair {n k : Nat} {c : Fin n → Fin k → Bool}
    (code : Function.Injective c) {a b : Fin n} (pair : a ≠ b)
    (meas P : Fin k → ℝ) {η θ Δ R Rmax : ℝ}
    (path : ∀ i, c a i ≠ c b i → Δ^2 ≤ P i * R)
    (positive : 0 < R) (short : R ≤ Rmax)
    (meter : ∀ i, |meas i - P i| ≤ η) (cut : η ≤ θ)
    (margin : (θ + η) * Rmax < Δ^2) : ∃ i, θ < meas i := by
  by_contra! missed
  apply pair
  apply code
  funext i
  by_contra neq
  exact (not_lt_of_ge (missed i))
    (guard_detects (path i neq) positive short (meter i) cut margin)

theorem invisible_path {I : Type*} (potential : I → ℝ)
    {a b : I} (same : potential a = potential b) (conductance : ℝ) :
    conductance * (potential a - potential b) = 0 := by rw [same,sub_self,mul_zero]

/-- Identity of observational data rules out a sound total classifier. -/
theorem shared_record {X Y : Type*} (read : X → Y) (known novel : X)
    (same : read known = read novel) (flag : Y → Bool)
    (nominal : flag (read known) = false) : flag (read novel) = false := by
  rw [← same,nominal]

end Industrial

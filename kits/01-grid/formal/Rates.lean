import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
Decay of each cosine band. Convexity of sinh on the positive axis and
a rational enclosure at 7/8 turn the exact root into a geometric rate.
-/
noncomputable section
namespace Blind
open Real

set_option maxHeartbeats 1800000

private theorem exp_caps :
    Real.exp (7/8) ≤ 241/100 ∧ 41/100 ≤ Real.exp (-(7/8)) ∧
      Real.exp (-(7/8)) ≤ 43/100 := by
  have hs : |(7/8:ℝ)| = 7/8 := abs_of_pos (by norm_num)
  have hp := Real.exp_bound (show |(7/8:ℝ)| ≤ 1 by norm_num [hs]) (show 0 < 5 by decide)
  have hn := Real.exp_bound (show |(-(7/8):ℝ)| ≤ 1 by norm_num [hs]) (show 0 < 5 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial,hs] at hp hn
  obtain ⟨h1,h2⟩ := abs_le.mp hp
  obtain ⟨h3,h4⟩ := abs_le.mp hn
  constructor
  · linarith
  constructor <;> linarith

private theorem lower_mu {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    7*v/8 ≤ Real.arsinh (Real.sin (Real.pi*v/2)) := by
  have hs : Real.sinh (7/8) ≤ 1 := by
    rw [Real.sinh_eq]
    linarith only [exp_caps.1, exp_caps.2.1]
  have hcv : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    apply convexOn_of_deriv2_nonneg' (convex_Ici _)
      Real.differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]
      exact Real.differentiable_cosh.differentiableOn
    · intro x hx
      simpa [Function.iterate_succ_apply,Real.deriv_sinh,Real.deriv_cosh]
        using (Real.sinh_nonneg_iff.mpr (show 0 ≤ x from hx))
  have h := hcv.2 (show (7/8:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0:ℝ) ∈ Set.Ici 0 by simp) hv.le (sub_nonneg.mpr hv1) (by ring)
  simp only [smul_eq_mul, Real.sinh_zero, mul_zero, add_zero] at h
  rw [← Real.sinh_le_sinh,Real.sinh_arsinh,show 7*v/8=v*(7/8) by ring,
    show Real.pi*v/2=Real.pi/2*v by ring]
  exact h.trans ((mul_le_of_le_one_right hv.le hs).trans (Real.le_sin_mul hv.le hv1))

def rate (v : ℝ) := Real.exp (-(2*Real.arsinh (Real.sin (Real.pi*v/2))))

private theorem root_id (x : ℝ) :
    Real.exp (-(2*x)) * (2*Real.sinh x)^2 = (1-Real.exp (-(2*x)))^2 := by
  rw [show -(2*x)=(-x)+(-x) by ring,Real.exp_add,Real.sinh_eq,Real.exp_neg]
  have hx := Real.exp_pos x
  field_simp
  ring

theorem rate_spec {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    0 < rate v ∧ rate v < 1 ∧
    rate v * (2*Real.sin (Real.pi*v/2))^2 = (1-rate v)^2 ∧
    rate v ≤ Real.exp (-(7*v/4)) := by
  have h := lower_mu hv hv1
  unfold rate
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_,
    Real.exp_le_exp.mpr (by linarith)⟩
  simpa only [Real.sinh_arsinh] using root_id (Real.arsinh (Real.sin (Real.pi*v/2)))

theorem rate_separated {i m : ℕ} (hi : i < m) (D : ℕ) :
    (rate (((i:ℝ)+1)/((m:ℝ)+1)))^D ≤ (Real.exp (-(7*(D:ℝ)/(4*((m:ℝ)+1)))))^(i+1) := by
  have h := rate_spec (show 0 < ((i:ℝ)+1)/((m:ℝ)+1) by positivity)
    (by apply (div_le_iff₀ (by positivity)).mpr; linarith [show (i:ℝ)<m by exact_mod_cast hi])
  apply (pow_le_pow_left₀ h.1.le h.2.2.2 D).trans
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  field_simp
  ring

theorem rate_decay {i m : ℕ} (hi : i < m) :
    (rate (((i:ℝ)+1)/((m:ℝ)+1)))^(m+1) ≤ 1/5 := by
  apply (rate_separated hi (m+1)).trans
  rw [← Real.exp_nat_mul]
  apply le_trans (b := Real.exp (-(7/8)) * Real.exp (-(7/8)))
  · rw [← Real.exp_add, Real.exp_le_exp]
    push_cast
    rw [show 7*((m:ℝ)+1)/(4*((m:ℝ)+1))=7/4 by field_simp; ring]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  · exact (mul_self_le_mul_self (Real.exp_pos _).le exp_caps.2.2).trans (by norm_num)

#print axioms rate_spec
#print axioms rate_separated
#print axioms rate_decay

end Blind

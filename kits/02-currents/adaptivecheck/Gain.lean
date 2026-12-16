import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Adaptive gain from per-drive estimates

All constants are real. The input estimates are the pilot, active and
passive estimates, and a gain witness from the local body inverse.
No continuum kernel estimates or existence of a physical drive are
asserted by this module.
-/

noncomputable section
namespace Adaptive

/-- h is the disk radius, s the contact floor, S its upper bound,
ω a relative drift budget and ε a voltage tolerance. -/
structure Regime where
  h : ℝ
  s : ℝ
  S : ℝ
  ω : ℝ
  ε : ℝ
  hpos : 0 < h
  hsmall : h ≤ 1
  s0 : 0 ≤ s
  sS : s ≤ S
  ω0 : 0 ≤ ω
  ω1 : ω ≤ 1
  ε0 : 0 ≤ ε

namespace Regime
variable (r : Regime)

def β : ℝ := r.h^3 / (r.h + r.s)
def pilot : ℝ := r.ε + r.ω * r.β
def target : ℝ := r.ε + r.ω * r.β^2

theorem S0 : 0 ≤ r.S := r.s0.trans r.sS
theorem denom : 0 < r.h + r.s := add_pos_of_pos_of_nonneg r.hpos r.s0
theorem beta_pos : 0 < r.β := div_pos (pow_pos r.hpos _) r.denom
theorem beta_mul : r.β * (r.h + r.s) = r.h^3 :=
  div_mul_cancel₀ _ r.denom.ne'

theorem beta_le : r.β ≤ r.h^2 := by
  unfold β
  rw [div_le_iff₀ r.denom, pow_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right r.s0) (sq_nonneg _)

theorem beta_one : r.β ≤ 1 :=
  r.beta_le.trans (pow_le_one₀ r.hpos.le r.hsmall)

theorem cube_le : r.h^3 ≤ (1+r.S) * r.β := by
  rw [← r.beta_mul, mul_comm (1+r.S)]
  exact mul_le_mul_of_nonneg_left (add_le_add r.hsmall r.sS) r.beta_pos.le

theorem pilot_nn : 0 ≤ r.pilot :=
  add_nonneg r.ε0 (mul_nonneg r.ω0 r.beta_pos.le)

theorem target_nn : 0 ≤ r.target :=
  add_nonneg r.ε0 (mul_nonneg r.ω0 (sq_nonneg _))

theorem target_le_pilot : r.target ≤ r.pilot := by
  unfold target pilot
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [pow_two]; exact mul_le_of_le_one_right r.beta_pos.le r.beta_one) r.ω0)

/-- One factor of the pilot error turns into the improved scale when
multiplied by the self-term coupling h³. -/
theorem scaled_pilot : r.h^3 * r.pilot ≤ (1+r.S)*r.target := by
  have h1 := mul_le_mul_of_nonneg_right
    ((pow_le_one₀ r.hpos.le r.hsmall (n:=3)).trans
      (le_add_of_nonneg_right r.S0)) r.ε0
  have h2 := mul_le_mul_of_nonneg_right r.cube_le (mul_nonneg r.ω0 r.beta_pos.le)
  unfold pilot target
  linarith only [h1,h2]

/-- Cancelling the leading passive terms changes the drift penalty
from first to second order in β. -/
theorem passive :
    r.ω*r.β*(r.ε + r.ω*r.β + r.β + r.h^3) ≤ (3+r.S)*r.target := by
  have hωβ := (mul_le_of_le_one_left r.beta_pos.le r.ω1).trans r.beta_one
  have h1 := mul_le_mul_of_nonneg_right
    (hωβ.trans (show (1:ℝ) ≤ 3+r.S by linarith only [r.S0])) r.ε0
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left r.beta_pos.le r.ω1) (mul_nonneg r.ω0 r.beta_pos.le)
  have h3 := mul_le_mul_of_nonneg_left r.cube_le (mul_nonneg r.ω0 r.beta_pos.le)
  unfold target
  linarith only [h1,h2,h3]

/-- At a strictly positive contact floor this gives the sixth power. -/
theorem positive_floor (hs : 0 < r.s) :
    r.target ≤ r.ε + r.ω * (r.h^6 / r.s^2) := by
  unfold target
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ r.ω0
  unfold β
  rw [div_pow, ← pow_mul]
  exact div_le_div_of_nonneg_left (pow_pos r.hpos _).le (pow_pos hs _)
    (pow_le_pow_left₀ r.s0 (le_add_of_nonneg_left r.hpos.le) _)

/-- With zero floor the improved scale is exactly fourth order. -/
theorem zero_floor (hs : r.s = 0) :
    r.target = r.ε + r.ω * r.h^4 := by
  have hb : r.β = r.h^2 := by
    unfold β
    rw [hs,add_zero,div_eq_iff r.hpos.ne']
    ring
  rw [target,hb,← pow_mul]

/-- Tunable absorption thresholds. a controls the active channel, b the
passive channel and c the gain of the selected point measurements. -/
structure Constants (r : Regime) where
  a : ℝ
  b : ℝ
  c : ℝ
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 < c
  active_small : a * r.h^3 ≤ 1/2
  passive_small : b * (1+2*a) * r.h^2 ≤ c/2

namespace Constants
variable {r : Regime} (k : Constants r)

def factor : ℝ := 2*k.b*(1+2*k.a*(1+r.S))/k.c

theorem factor_nn : 0 ≤ k.factor := by
  have := k.c0
  have := k.a0
  have := k.b0
  have := r.S0
  unfold factor
  positivity

/-- First absorption eliminates the self-term error from its own RHS. -/
theorem active {D ρ : ℝ} (hD : 0 ≤ D)
    (ha : D ≤ k.a * (r.pilot + ρ + r.h^3*D)) :
    D ≤ 2*k.a*(r.pilot+ρ) := by
  linarith only [ha,mul_le_mul_of_nonneg_right k.active_small hD]

/-- A per-drive passive estimate after eliminating the active contacts. -/
theorem passive_drive {D ρ p : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (ha : D ≤ k.a * (r.pilot + ρ + r.h^3*D))
    (hp : p ≤ k.b * (r.target + r.h^2*ρ + r.h^3*D)) :
    p ≤ k.b * ((1+2*k.a*(1+r.S))*r.target + (1+2*k.a)*r.h^2*ρ) := by
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ k.b0
  have h1 := mul_le_mul_of_nonneg_left (k.active hD ha) (pow_pos r.hpos 3).le
  have h2 := mul_le_mul_of_nonneg_left r.scaled_pilot k.a0
  have h3 : r.h^3 ≤ r.h^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) r.hsmall
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hρ) k.a0
  linarith only [h1,h2,h4]

/-- Second absorption bounds the body distance. The witness i can depend
on the compared pair of bodies. D and p may change with the drive. -/
theorem gain {I : Type*} {ρ : ℝ} (hρ : 0 ≤ ρ) (D p : I → ℝ)
    (hD : ∀ i, 0 ≤ D i)
    (ha : ∀ i, D i ≤ k.a * (r.pilot + ρ + r.h^3*D i))
    (hp : ∀ i, p i ≤ k.b * (r.target + r.h^2*ρ + r.h^3*D i))
    (hw : ∃ i, k.c * ρ ≤ p i) :
    ρ ≤ k.factor * r.target ∧
      ∀ j, D j ≤ 2*k.a*(1+k.factor)*r.pilot := by
  obtain ⟨i,hi⟩ := hw
  have hpass := k.passive_drive (hD i) hρ (ha i) (hp i)
  have hh := mul_le_mul_of_nonneg_right k.passive_small hρ
  have hfinal : ρ ≤ k.factor * r.target := by
    rw [factor, div_mul_eq_mul_div, le_div_iff₀ k.c0]
    linarith only [hi,hpass,hh]
  refine ⟨hfinal, fun j => ?_⟩
  apply (k.active (hD j) (ha j)).trans
  have haux := hfinal.trans (mul_le_mul_of_nonneg_left r.target_le_pilot k.factor_nn)
  linarith only [mul_le_mul_of_nonneg_left haux k.a0]

end Constants
end Regime
end Adaptive
#print axioms Adaptive.Regime.scaled_pilot
#print axioms Adaptive.Regime.passive
#print axioms Adaptive.Regime.positive_floor
#print axioms Adaptive.Regime.zero_floor
#print axioms Adaptive.Regime.Constants.active
#print axioms Adaptive.Regime.Constants.passive_drive
#print axioms Adaptive.Regime.Constants.gain

namespace Adaptive.Regime

/-- The scale obtained with two auxiliary voltage differences. -/
def improved (r : Regime) : ℝ := r.ε + r.ω * r.h * r.β^2

variable (r : Regime)

theorem improved_positive (hs : 0 < r.s) :
    r.improved ≤ r.ε + r.ω * (r.h^7 / r.s^2) := by
  have a := r.positive_floor hs
  unfold target at a
  have b := mul_le_mul_of_nonneg_left a r.hpos.le
  unfold improved
  rw [show r.h^7 / r.s^2 = r.h * (r.h^6 / r.s^2) by ring]
  linarith only [b]

theorem improved_zero (hs : r.s = 0) :
    r.improved = r.ε + r.ω * r.h^5 := by
  have b := r.zero_floor hs
  unfold target at b
  unfold improved
  linarith only [congrArg (fun x : ℝ => r.h*x) b]

/-- Two auxiliary readings control the primary contact contribution.
The hypothesis is the scale of the invertible 2 by 2 sensitivity test. -/
theorem primary {a ρ D : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hp : r.h*r.β*D ≤ a*(r.ε+ρ+r.ω*r.h^2*r.β)) :
    r.β^2*D ≤ a*(r.improved+r.h*ρ) := by
  have t := mul_le_mul_of_nonneg_left hp r.beta_pos.le
  have u := mul_le_mul_of_nonneg_left r.beta_le (mul_nonneg ha hρ)
  have bh : r.β ≤ r.h := r.beta_le.trans (by
    rw [pow_two]
    exact mul_le_of_le_one_right r.hpos.le r.hsmall)
  have v := mul_le_mul_of_nonneg_left bh (mul_nonneg ha r.ε0)
  apply le_of_mul_le_mul_left _ r.hpos
  unfold improved
  linarith only [t,u,v]

theorem helpers {a ρ D : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hp : D ≤ a*(ρ+r.ε+r.ω)) :
    r.h*r.β^2*D ≤ a*(r.improved+r.h*ρ) := by
  have t := mul_le_mul_of_nonneg_left hp (mul_nonneg r.hpos.le (sq_nonneg r.β))
  have b := pow_le_one₀ r.beta_pos.le r.beta_one (n:=2)
  have u := mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg ha hρ) r.hpos.le)
  have v := mul_le_mul_of_nonneg_left
    (mul_le_one₀ r.hsmall (sq_nonneg r.β) b) (mul_nonneg ha r.ε0)
  unfold improved
  linarith only [t,u,v]

/-- Eliminate both types of contact error on the drive with the gain witness. -/
theorem four_gain {I : Type*} {a b c ρ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (small : b*(1+2*a)*r.h ≤ c/2)
    (D P y : I → ℝ)
    (aux : ∀ i, r.h*r.β*D i ≤ a*(r.ε+ρ+r.ω*r.h^2*r.β))
    (allP : ∀ i, P i ≤ a*(ρ+r.ε+r.ω))
    (main : ∀ i, y i ≤ b*(r.improved + r.h^2*ρ + r.β^2*D i + r.h*r.β^2*P i))
    (witness : ∃ i, c*ρ ≤ y i) :
    ρ ≤ (2*b*(1+2*a)/c) * r.improved := by
  obtain ⟨i,hi⟩ := witness
  have h2 : r.h^2 ≤ r.h := by
    rw [pow_two]
    exact mul_le_of_le_one_right r.hpos.le r.hsmall
  have hp := mul_le_mul_of_nonneg_left (r.primary ha hρ (aux i)) hb
  have hq := mul_le_mul_of_nonneg_left (r.helpers ha hρ (allP i)) hb
  have hu := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb hρ)
  have ht := mul_le_mul_of_nonneg_right small hρ
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hi,main i,hp,hq,hu,ht]

end Adaptive.Regime

#print axioms Adaptive.Regime.improved_positive
#print axioms Adaptive.Regime.improved_zero
#print axioms Adaptive.Regime.primary
#print axioms Adaptive.Regime.helpers
#print axioms Adaptive.Regime.four_gain

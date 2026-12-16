import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative separation by two coupled data blocks

The distances in each data block can be supremum norms on finitely many
transfer measurements. The parameter spaces need not be vector spaces.
The continuum forward estimates are inputs.
-/

noncomputable section
namespace Electrode

/-- The two comparison inequalities are a D ≤ ΔP + b Z and c Z ≤ ΔQ + d D.
Here D is body distance and Z is contact distance. -/
structure Margins where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 ≤ b
  hc : 0 < c
  hd : 0 ≤ d
  dominance : b*d < a*c

namespace Margins
variable (m : Margins)

def det : ℝ := m.a*m.c - m.b*m.d

theorem det_pos : 0 < m.det := sub_pos.mpr m.dominance

/-- Inverse bound with distinct tolerances for the two data blocks. -/
theorem inverse {D Z P Q : ℝ}
    (hP : m.a * D ≤ P + m.b * Z)
    (hQ : m.c * Z ≤ Q + m.d * D) :
    D ≤ (m.c * P + m.b * Q) / m.det ∧
    Z ≤ (m.d * P + m.a * Q) / m.det := by
  constructor
  · apply (le_div_iff₀ m.det_pos).mpr
    unfold det
    linarith only [mul_le_mul_of_nonneg_left hP m.hc.le,
      mul_le_mul_of_nonneg_left hQ m.hb]
  · apply (le_div_iff₀ m.det_pos).mpr
    unfold det
    linarith only [mul_le_mul_of_nonneg_left hP m.hd,
      mul_le_mul_of_nonneg_left hQ m.ha.le]

/-- These constants cannot be improved using just the two inequalities.
The displayed nonnegative pair attains both inequalities at equality. -/
theorem tight {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    let D := (m.c*P + m.b*Q) / m.det
    let Z := (m.d*P + m.a*Q) / m.det
    0 ≤ D ∧ 0 ≤ Z ∧ m.a*D = P + m.b*Z ∧ m.c*Z = Q + m.d*D := by
  dsimp
  have h := m.det_pos
  refine ⟨div_nonneg (add_nonneg (mul_nonneg m.hc.le hP)
    (mul_nonneg m.hb hQ)) h.le,
    div_nonneg (add_nonneg (mul_nonneg m.hd hP)
    (mul_nonneg m.ha.le hQ)) h.le, ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_eq_iff_eq_add, ← sub_div,
      div_eq_iff h.ne']
    unfold det
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_eq_iff_eq_add, ← sub_div,
      div_eq_iff h.ne']
    unfold det
    ring

end Margins

variable {X C U V : Type*} [MetricSpace X] [MetricSpace C]
  [MetricSpace U] [MetricSpace V]

/-- Calibrated two-block forward maps. -/
structure Joint (X C U V : Type*) [MetricSpace X] [MetricSpace C]
    [MetricSpace U] [MetricSpace V] where
  m : Margins
  P : X → C → U
  Q : X → C → V
  first : ∀ x x' z z', m.a * dist x x' ≤
    dist (P x z) (P x' z') + m.b * dist z z'
  second : ∀ x x' z z', m.c * dist z z' ≤
    dist (Q x z) (Q x' z') + m.d * dist x x'

namespace Joint
variable (J : Joint X C U V)

def data (w : X × C) : U × V := (J.P w.1 w.2, J.Q w.1 w.2)

theorem separation (x y : X) (z w : C) :
    dist x y ≤ (J.m.c * dist (J.P x z) (J.P y w) +
      J.m.b * dist (J.Q x z) (J.Q y w)) / J.m.det ∧
    dist z w ≤ (J.m.d * dist (J.P x z) (J.P y w) +
      J.m.a * dist (J.Q x z) (J.Q y w)) / J.m.det :=
  J.m.inverse (J.first x y z w) (J.second x y z w)

/-- Equal joint data force both parameters to agree. -/
theorem injective : Function.Injective J.data := by
  rintro ⟨x,z⟩ ⟨y,w⟩ h
  have hp : J.P x z = J.P y w := congrArg Prod.fst h
  have hq : J.Q x z = J.Q y w := congrArg Prod.snd h
  have H := J.separation x y z w
  rw [hp, hq, dist_self, dist_self, mul_zero, mul_zero, mul_zero, mul_zero,
      zero_add, zero_div] at H
  exact Prod.ext (dist_le_zero.mp H.1) (dist_le_zero.mp H.2)

/-- A noisy observation with bounds ε,η and a fit with residuals r,s.
This applies to any fit meeting the stated tolerances. -/
theorem fitted {x y : X} {z w : C} {u : U} {v : V} {ε η r s : ℝ}
    (hx : dist (J.P x z) u ≤ ε) (hz : dist (J.Q x z) v ≤ η)
    (hy : dist (J.P y w) u ≤ r) (hw : dist (J.Q y w) v ≤ s) :
    dist x y ≤ (J.m.c * (ε+r) + J.m.b * (η+s)) / J.m.det ∧
    dist z w ≤ (J.m.d * (ε+r) + J.m.a * (η+s)) / J.m.det := by
  have hP := (dist_triangle_right _ _ _).trans (add_le_add hx hy)
  have hQ := (dist_triangle_right _ _ _).trans (add_le_add hz hw)
  exact J.m.inverse ((J.first x y z w).trans (add_le_add hP le_rfl))
    ((J.second x y z w).trans (add_le_add hQ le_rfl))

end Joint

/-- Nonexpansive retraction from a data vector space to an admissible
contact set. The distance on C is inherited from the data space. -/
structure Clamp (C V : Type*) [MetricSpace C] [MetricSpace V] where
  embed : C → V
  clip : V → C
  iso : ∀ z w, dist (embed z) (embed w) = dist z w
  fixes : ∀ z, clip (embed z) = z
  nonexp : ∀ v v', dist (clip v) (clip v') ≤ dist v v'

section Additive
variable {W : Type*} [NormedAddCommGroup W]

theorem sub_dist (x y x' y' : W) :
    dist (x - y) (x' - y') ≤ dist x x' + dist y y' := by
  simp only [dist_eq_norm]
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

theorem main_dist (x y x' y' : W) :
    dist x x' ≤ dist (x + y) (x' + y') + dist y y' := by
  simpa only [add_sub_cancel_right] using sub_dist (x+y) y (x'+y') y'
end Additive

/-- F is an ideal body map. Its measurement perturbation is p.
The scaled contact data are the contact vector itself plus q.
The comparison hypotheses are uniform over all admissible parameters. -/
structure Model (X C U V : Type*) [MetricSpace X] [MetricSpace C]
    [NormedAddCommGroup U] [NormedAddCommGroup V] where
  box : Clamp C V
  F : X → U
  p : X → C → U
  q : X → C → V
  gain : ℝ
  loss : ℝ
  b : ℝ
  d : ℝ
  k : ℝ
  gain_loss : loss < gain
  hb : 0 ≤ b
  hd : 0 ≤ d
  hk : 0 ≤ k
  hk1 : k < 1
  dominance : b*d < (gain-loss)*(1-k)
  ideal : ∀ x y, gain * dist x y ≤ dist (F x) (F y)
  p_bound : ∀ x y z w, dist (p x z) (p y w) ≤ loss * dist x y + b * dist z w
  q_bound : ∀ x y z w, dist (q x z) (q y w) ≤ d * dist x y + k * dist z w

namespace Model
variable {B E : Type*} [NormedAddCommGroup B] [NormedAddCommGroup E]
variable (M : Model X C B E)

def margins : Margins :=
  ⟨M.gain-M.loss, M.b, 1-M.k, M.d, sub_pos.mpr M.gain_loss, M.hb,
    sub_pos.mpr M.hk1, M.hd, M.dominance⟩

def P (x : X) (z : C) := M.F x + M.p x z
def Q (x : X) (z : C) := M.box.embed z + M.q x z

theorem first (x y : X) (z w : C) : (M.gain-M.loss) * dist x y ≤
    dist (M.P x z) (M.P y w) + M.b * dist z w := by
  have h := main_dist (M.F x) (M.p x z) (M.F y) (M.p y w)
  unfold P
  linarith only [M.ideal x y, h, M.p_bound x y z w]

theorem second (x y : X) (z w : C) : (1-M.k) * dist z w ≤
    dist (M.Q x z) (M.Q y w) + M.d * dist x y := by
  have h := main_dist (M.box.embed z) (M.q x z) (M.box.embed w) (M.q y w)
  rw [M.box.iso] at h
  unfold Q
  linarith only [h, M.q_bound x y z w]

def joint : Joint X C B E := ⟨M.margins, M.P, M.Q, M.first, M.second⟩

theorem data_injective : Function.Injective M.joint.data := M.joint.injective

end Model
end Electrode

#print axioms Electrode.Margins.inverse
#print axioms Electrode.Margins.tight
#print axioms Electrode.Joint.injective
#print axioms Electrode.Joint.fitted
#print axioms Electrode.Model.data_injective

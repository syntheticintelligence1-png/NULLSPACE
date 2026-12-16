import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Separating radius and relative conductivity for a ball

This module treats the two material coefficients as given. Both the
Jacobian determinant and global injectivity are proved. No spherical
harmonic expansion or estimate on the transmission remainder is assumed
to have been formalized.
-/

noncomputable section
namespace Electrode.Material

def A (r k : ℝ) := r^3 * (1-k) / (k+2)
def B (r k : ℝ) := r^5 * 2 * (1-k) / (2*k+3)

/-- Determinant of the four genuine real partial derivatives. -/
def jac (r k : ℝ) :=
  deriv (fun R => A R k) r * deriv (fun K => B r K) k -
  deriv (fun K => A r K) k * deriv (fun R => B R k) r

theorem jac_eq (r k : ℝ) (hk : 0 < k) :
    jac r k = 30 * r^7 * (1-k) * (k+1) / ((k+2)^2 * (2*k+3)^2) := by
  have h1 : k+2 ≠ 0 := by positivity
  have h2 : 2*k+3 ≠ 0 := by positivity
  have ar := (((hasDerivAt_pow 3 r).mul_const (1-k)).div_const (k+2)).deriv
  have br := ((((hasDerivAt_pow 5 r).mul_const 2).mul_const (1-k)).div_const
    (2*k+3)).deriv
  have ak := ((((hasDerivAt_id' k).const_sub 1).const_mul (r^3)).div
    ((hasDerivAt_id' k).add_const 2) h1).deriv
  have bk := ((((hasDerivAt_id' k).const_sub 1).const_mul (r^5*2)).div
    (((hasDerivAt_id' k).const_mul 2).add_const 3) h2).deriv
  unfold jac A B
  rw [ar,bk,ak,br]
  norm_num
  field_simp
  ring

theorem jac_ne {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (h : k ≠ 1) :
    jac r k ≠ 0 := by
  rw [jac_eq r k hk]
  have h1 : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) h1)
    (by positivity)) (by positivity)

/-- Eliminate contrast without dividing by the dipole coefficient. -/
theorem relation (r k : ℝ) (hk : 0 < k) :
    B r k * (5*r^3 - A r k) = 6 * A r k * r^5 := by
  unfold A B
  have h1 : k+2 ≠ 0 := by positivity
  have h2 : 2*k+3 ≠ 0 := by positivity
  field_simp
  ring

theorem dipole_nonzero {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (h : k ≠ 1) :
    A r k ≠ 0 := by
  unfold A
  exact div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr (Ne.symm h)))
    (by positivity)

theorem dipole_lt {r k : ℝ} (hr : 0 < r) (hk : 0 < k) : A r k < r^3 := by
  unfold A
  apply (div_lt_iff₀ (by positivity : 0 < k+2)).mpr
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem pow_gap {R r : ℝ} (hr : 0 < r) (h : r < R) :
    R^5-r^5 ≤ 5*R^4*(R-r) := by
  have ht : 0 < R-r := sub_pos.mpr h
  have hp : 0 ≤ 10*r^3*(R-r)^2 + 20*r^2*(R-r)^3 + 15*r*(R-r)^4 + 4*(R-r)^5 :=
    by positivity
  linarith only [hp]

/-- A finite secant bound at fixed A. -/
theorem secant {R r a : ℝ} (hr : 0 < r) (h : r < R) (ha : a ≤ r^3) :
    5*r^4*R^3*(R-r) ≤ R^5*(5*r^3-a)-r^5*(5*R^3-a) := by
  have h1 : 0 ≤ R^5-r^5 :=
    sub_nonneg.mpr (pow_lt_pow_left₀ h hr.le (by decide : 5 ≠ 0)).le
  have hc := (mul_le_mul_of_nonneg_right ha h1).trans
    (mul_le_mul_of_nonneg_left (pow_gap hr h) (by positivity))
  linarith only [hc]

theorem unique_radius {r R a b : ℝ} (hr : 0 < r) (hR : 0 < R)
    (ha : a ≠ 0) (har : a ≤ r^3) (haR : a ≤ R^3)
    (h1 : b*(5*r^3-a) = 6*a*r^5) (h2 : b*(5*R^3-a) = 6*a*R^5) :
    r = R := by
  have he : R^5*(5*r^3-a)-r^5*(5*R^3-a) = 0 := by
    apply (mul_eq_zero.mp (show 6*a*(R^5*(5*r^3-a)-r^5*(5*R^3-a)) = 0 from by
      calc
        _ = (6*a*R^5)*(5*r^3-a)-(6*a*r^5)*(5*R^3-a) := by ring
        _ = 0 := by rw [← h1,← h2]; ring)).resolve_left
    exact mul_ne_zero (by norm_num) ha
  rcases lt_trichotomy r R with h|h|h
  · have hp : 0 < 5*r^4*R^3*(R-r) := by
      have hh := sub_pos.mpr h
      positivity
    linarith only [secant hr h har, he,hp]
  · exact h
  · have hp : 0 < 5*R^4*r^3*(r-R) := by
      have hh := sub_pos.mpr h
      positivity
    linarith only [secant hR h haR, he,hp]

theorem injective {r k R K : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hR : 0 < R) (hK : 0 < K) (h : k ≠ 1)
    (ha : A r k = A R K) (hb : B r k = B R K) :
    r = R ∧ k = K := by
  have hm := relation R K hK
  have hn := dipole_lt hR hK
  rw [← ha,← hb] at hm
  rw [← ha] at hn
  have he := unique_radius hr hR (dipole_nonzero hr hk h)
    (dipole_lt hr hk).le hn.le (relation r k hk) hm
  subst R
  have h1 : k+2 ≠ 0 := by positivity
  have h2 : K+2 ≠ 0 := by positivity
  unfold A at ha
  have hc := (div_eq_div_iff h1 h2).mp ha
  have ht : 3*r^3*(k-K) = 0 := by linarith only [hc]
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by positivity))⟩

end Electrode.Material
#print axioms Electrode.Material.jac_eq
#print axioms Electrode.Material.jac_ne
#print axioms Electrode.Material.relation
#print axioms Electrode.Material.secant
#print axioms Electrode.Material.injective

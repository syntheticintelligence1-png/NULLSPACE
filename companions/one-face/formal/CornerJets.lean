import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Algebra behind a one-face precision obstruction

The polynomial formulas below are inputs. No analytic Taylor remainder
estimate, convergence of mode sums or Kirchhoff representation is assumed
to have been formalized by these identities. The product estimate starts
from explicit bounds on two linear voltage drops.
-/

noncomputable section
namespace CornerJets

/-- The degree-two terms from sinc(i u), cos(j v), cosh(k μ). -/
def a2 (i u : ℝ) : ℝ := -(i*u)^2 / 6
def b2 (j v : ℝ) : ℝ := -(j*v)^2 / 2
def c2 (k u v : ℝ) : ℝ := k^2 * (u^2 + v^2) / 2

def quadratic (i j k u v : ℝ) : ℝ := a2 i u + b2 j v + c2 k u v

/-- The quadratic terms disappear from the difference whenever the
    shifts in the two transverse squares are 1/3 of the axial shift. -/
theorem quadratic_shift (i j k i' j' k' u v : ℝ)
    (h₁ : i'^2 - i^2 = 3 * (k'^2 - k^2)) (h₂ : j'^2 - j^2 = k'^2 - k^2) :
    quadratic i j k u v = quadratic i' j' k' u v := by
  unfold quadratic a2 b2 c2
  have hu := congrArg (fun s : ℝ => s * u^2) h₁
  have hv := congrArg (fun s : ℝ => s * v^2) h₂
  dsimp only at hu hv
  linarith only [hu,hv]

theorem quadratic_cancel (u v : ℝ) :
    quadratic 2 (3/2) (3/2) u v = quadratic 4 (5/2) (5/2) u v := by
  apply quadratic_shift <;> norm_num

/-- Degree-four correction to μ² from the lattice dispersion equation. -/
def mu4 (u v : ℝ) : ℝ := -(u^4 + v^4 + (u^2 + v^2)^2) / 12

theorem dispersion_degree_four (u v : ℝ) :
    mu4 u v + (u^2 + v^2)^2 / 12 = -(u^4+v^4) / 12 := by
  unfold mu4
  ring

def quartic (i j k u v : ℝ) : ℝ :=
  (i*u)^4/120 + (j*v)^4/24 + k^4*(u^2+v^2)^2/24 + k^2 * mu4 u v / 2 +
    a2 i u * b2 j v + a2 i u * c2 k u v + b2 j v * c2 k u v

theorem quartic_difference (u v : ℝ) :
    quartic 2 (3/2) (3/2) u v - quartic 4 (5/2) (5/2) u v =
    3 * (3*u^4 + 4*u^2*v^2 + 4*v^4) / 2 := by
  unfold quartic a2 b2 c2 mu4
  ring

/-- For unit bulk conductance the response amplitude is loss/(1-loss*R).
    Selecting loss=1/(s+R) realizes amplitude 1/s. -/
def amp (loss R : ℝ) : ℝ := loss / (1 - loss * R)

theorem realize (s R : ℝ) (hs : 2 ≤ s) (hs' : s ≤ 8)
    (hR : 0 ≤ R) (hR' : R ≤ 1) :
    let loss := 1/(s+R)
    1/10 ≤ loss ∧ loss ≤ 1 ∧ 0 < 1-loss*R ∧ amp loss R = 1/s := by
  dsimp only
  have hp : 0 < s + R := by linarith
  have hpos : 0 < s := by linarith
  have hden : 0 < 1 - 1/(s+R) * R := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hp]
    linarith
  refine ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith), hden, ?_⟩
  unfold amp
  rw [div_eq_iff hden.ne']
  field_simp

theorem matched_losses (R S : ℝ) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hS : 0 ≤ S) (hS' : S ≤ 1) :
    ∃ l m : ℝ, (1/10 ≤ l ∧ l ≤ 1) ∧ (1/10 ≤ m ∧ m ≤ 1) ∧
      amp l R = 1/2 ∧ amp m S = 1/8 := by
  obtain ⟨a,b,_,d⟩ := realize 2 R (by norm_num) (by norm_num) hR hR'
  obtain ⟨e,f,_,h⟩ := realize 8 S (by norm_num) (by norm_num) hS hS'
  exact ⟨_,_,⟨a,b⟩,⟨e,f⟩,d,h⟩

/-- Two linear drops of order n⁻³ and matched residuals of order n⁻⁷
    imply an n⁻¹⁰ bound for the bilinear response difference. -/
theorem product_bound (a b c d A C n : ℝ)
    (ha : |a| ≤ A/n^3) (hd : |d| ≤ A/n^3)
    (hac : |a-c| ≤ C/n^7) (hbd : |b-d| ≤ C/n^7) :
    |a*b-c*d| ≤ 2*A*C/n^10 := by
  rw [show a*b-c*d = a*(b-d) + d*(a-c) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ A/n^3 * (C/n^7) + A/n^3 * (C/n^7) :=
      add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hd hac (abs_nonneg _) ((abs_nonneg _).trans hd))
    _ = _ := by ring

/-- x,y are the drops of the second edge. They are divided by two because
    the second amplitude is one quarter of the first. -/
theorem weighted_obstruction (a b x y A C n : ℝ)
    (ha : |a| ≤ A/n^3) (hy : |y/2| ≤ A/n^3)
    (hax : |a-x/2| ≤ C/n^7) (hby : |b-y/2| ≤ C/n^7) :
    |(1/2)*a*b - (1/8)*x*y| ≤ A*C/n^10 := by
  rw [show (1/2)*a*b - (1/8)*x*y = (a*b-x/2*(y/2))/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (product_bound a b (x/2) (y/2) A C n ha hy hax hby).trans_eq (by ring)

end CornerJets

#print axioms CornerJets.quadratic_cancel
#print axioms CornerJets.quartic_difference
#print axioms CornerJets.matched_losses
#print axioms CornerJets.weighted_obstruction

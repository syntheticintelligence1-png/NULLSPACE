import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A complex fractional-linear transfer with independent coefficient disks. -/
namespace Wave

structure Disk where
  center : ℂ
  radius : ℝ

def Disk.has (s : Disk) (x : ℂ) : Prop := ‖x - s.center‖ ≤ s.radius

structure Layer where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

noncomputable def Layer.apply (f : Layer) (x : ℂ) : ℂ :=
  (f.a*x + f.b) / (f.c*x + f.d)

def Valid (f : Layer) (s t : Disk) : Prop :=
  ∀ x, s.has x → f.c*x + f.d ≠ 0 ∧ t.has (f.apply x)

theorem triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)

theorem magnitude {x p : ℂ} {h : ℝ} (inside : ‖x-p‖ ≤ h) : ‖x‖ ≤ ‖p‖ + h := by
  linarith only [inside,norm_sub_norm_le x p]

theorem affine_error {x p a b A B : ℂ} {h u v : ℝ}
    (inside : ‖x-p‖ ≤ h) (ha : ‖a-A‖ ≤ u) (hb : ‖b-B‖ ≤ v) :
    ‖(a*x+b)-(A*p+B)‖ ≤ ‖A‖*h + u*(‖p‖+h) + v := by
  have he : (a*x+b)-(A*p+B) = A*(x-p) + (a-A)*x + (b-B) := by ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hb)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left inside (norm_nonneg _))
    (mul_le_mul ha (magnitude inside) (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem denom_lower {x p c d C D : ℂ} {h ec ed m : ℝ}
    (inside : ‖x-p‖ ≤ h) (hc : ‖c-C‖ ≤ ec) (hd : ‖d-D‖ ≤ ed)
    (low : m ≤ ‖C*p+D‖ - ‖C‖*h - ec*(‖p‖+h) - ed) :
    m ≤ ‖c*x+d‖ := by
  have u := norm_sub_norm_le (C*p+D) (c*x+d)
  rw [norm_sub_rev] at u
  linarith only [u,low,affine_error inside hc hd]

theorem changed_coef {a c A C : ℂ} (y : ℂ) {ea ec : ℝ}
    (ha : ‖a-A‖ ≤ ea) (hc : ‖c-C‖ ≤ ec) :
    ‖(a-y*c)-(A-y*C)‖ ≤ ea+‖y‖*ec := by
  rw [show (a-y*c)-(A-y*C)=(a-A)-y*(c-C) by ring]
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

theorem residual {x p a b c d A B C D : ℂ} (y : ℂ) {h ea eb ec ed : ℝ}
    (inside : ‖x-p‖ ≤ h) (ha : ‖a-A‖ ≤ ea) (hb : ‖b-B‖ ≤ eb)
    (hc : ‖c-C‖ ≤ ec) (hd : ‖d-D‖ ≤ ed) :
    ‖(a*x+b)-(c*x+d)*y‖ ≤ ‖(A-y*C)*p+B-y*D‖ + ‖A-y*C‖*h +
      (ea+‖y‖*ec)*(‖p‖+h) + eb + ‖y‖*ed := by
  have h1 := affine_error inside (changed_coef y ha hc) (changed_coef y hb hd)
  have h2 := magnitude h1
  rw [show (a*x+b)-(c*x+d)*y = (a-y*c)*x+(b-y*d) by ring,
      show (A-y*C)*p+B-y*D = (A-y*C)*p+(B-y*D) by ring]
  exact h2.trans (le_of_eq (by ring))

theorem fractional_layer {a b c d A B C D p y : ℂ} {h r ea eb ec ed m : ℝ}
    (ha : ‖a-A‖ ≤ ea) (hb : ‖b-B‖ ≤ eb) (hc : ‖c-C‖ ≤ ec) (hd : ‖d-D‖ ≤ ed)
    (positive : 0 < m) (rad : 0 ≤ r)
    (low : m ≤ ‖C*p+D‖ - ‖C‖*h - ec*(‖p‖+h) - ed)
    (budget : ‖(A-y*C)*p+B-y*D‖ + ‖A-y*C‖*h +
      (ea+‖y‖*ec)*(‖p‖+h) + eb + ‖y‖*ed ≤ m*r) :
    Valid ⟨a,b,c,d⟩ ⟨p,h⟩ ⟨y,r⟩ := by
  intro x inside
  have lower := denom_lower (x := x) (p := p) inside hc hd low
  have pos := positive.trans_le lower
  have nz := norm_pos_iff.mp pos
  refine ⟨nz,?_⟩
  change ‖(a*x+b)/(c*x+d)-y‖ ≤ r
  rw [div_sub' nz,norm_div,div_le_iff₀ pos,mul_comm r]
  exact ((residual y inside ha hb hc hd).trans budget).trans
    (mul_le_mul_of_nonneg_right lower rad)

end Wave

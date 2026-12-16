import Decision
import Spectral

/-!
# From a normalized passive transfer to an integer measurement row

All voltage-like quantities in a witness use the same output unit,
e.g. nanovolts, including the disk radius, noise and both rounding errors.
These hypotheses must be justified externally for every latent possibility.
-/

namespace Triage
open scoped InnerProductSpace

inductive Axis where | re | im

def coordinate (axis : Axis) (z : ℂ) : ℝ :=
  match axis with
  | .re => z.re
  | .im => z.im

theorem projection (axis : Axis) (z w : ℂ) :
    |coordinate axis z - coordinate axis w| ≤ ‖z - w‖ := by
  cases axis
  · exact Complex.abs_re_le_norm (z - w)
  · exact Complex.abs_im_le_norm (z - w)

structure Witness (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (q : Nat) where
  band : Band
  count : Int
  axis : Axis
  a : E
  b : E
  x : E
  t : E
  U : ℂ
  L : ℂ
  V : ℂ
  measured : ℂ
  rad : ℝ
  offset : ℝ
  noise : ℝ
  rounding : ℝ
  solve : b = x + t
  passive : 0 ≤ (⟪x, t⟫_ℂ).re
  gram : U - L = ⟪a, b⟫_ℂ
  model : V = U - ⟪a, x⟫_ℂ
  nonneg : 0 ≤ rad
  energy : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ 4 * rad ^ 2
  centerError : |coordinate axis ((U + L) / 2) - (band.center : ℝ)| ≤ offset
  readError : ‖measured - V‖ ≤ noise
  digitError : |(count : ℝ) - coordinate axis measured| ≤ rounding
  budget : rad + offset + noise + rounding ≤ (band.radius : ℝ) + (q : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : Nat}

theorem inside_of_witness (w : Witness E q) : inside w.band q w.count = true := by
  have hd := contact_disk w.solve w.passive w.gram w.model
  have hd' : ‖w.V - (w.U + w.L)/2‖ ≤ w.rad := by
    apply (sq_le_sq₀ (norm_nonneg _) w.nonneg).mp
    linarith only [hd, w.energy]
  have hm := (projection w.axis w.measured w.V).trans w.readError
  have hv := (projection w.axis w.V ((w.U + w.L)/2)).trans hd'
  have h : |(w.count : ℝ) - (w.band.center : ℝ)| ≤ (w.band.radius : ℝ) + (q : ℝ) := by
    refine (abs_sub_le _ (coordinate w.axis w.measured) _).trans ?_
    refine (add_le_add w.digitError (abs_sub_le _ (coordinate w.axis w.V) _)).trans ?_
    refine (add_le_add le_rfl (add_le_add hm
      (abs_sub_le _ (coordinate w.axis ((w.U + w.L)/2)) _))).trans ?_
    exact (add_le_add le_rfl (add_le_add le_rfl (add_le_add hv w.centerError))).trans
      (by linarith only [w.budget])
  have hx := abs_le.mp h
  simp only [inside, decide_eq_true_eq]
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;>
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] <;> linarith only [hx.1, hx.2]

theorem fit_of_witnesses (ws : List (Witness E q)) :
    fits q (ws.map Witness.band) (ws.map Witness.count) = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [fits, inside_of_witness w, ih]

/-- Composition all the way from transfer identities and deterministic budgets
to the verdict. The true row, its label and all physical bounds are inputs. -/
theorem report_from_transfers {rows : List Row} {r : Row} {l : Label}
    (ws : List (Witness E q)) (present : r ∈ rows)
    (data : r.data = ws.map Witness.band)
    (report : classify rows q (ws.map Witness.count) = some l) : r.label = l := by
  apply decision_sound present _ report
  rw [data]
  exact fit_of_witnesses ws

end Triage

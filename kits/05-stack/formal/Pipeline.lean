import Acoustic
import Aperture
import Patches
import Decision

/-! Fold, leakage, electronics and classification. -/
namespace Wave
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Trace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  input : Disk
  start : ℂ
  layers : List Stage
  T : E →ₗ[ℂ] E
  e : E
  p : E
  q : E
  tx : ℝ
  rx : ℝ
  g : ℂ
  G : ℂ
  o : ℂ
  O : ℂ
  η : ℝ
  κ : ℝ
  noise : ℝ
  measured : ℂ
  inside : input.has start
  cert : Checked input layers
  unit : ⟪e,e⟫_ℂ = 1
  eigen : T e = (propagate start layers) • e
  receive : ⟪q,e⟫_ℂ = 0
  transmit : ⟪e,p⟫_ℂ = 0
  invariant : ∀ v, ⟪e,v⟫_ℂ = 0 → ⟪e,T v⟫_ℂ = 0
  passive : ∀ v, ‖T v‖ ≤ ‖v‖
  ht : ‖p‖ ≤ tx
  hr : ‖q‖ ≤ rx
  gain : ‖g-G‖ ≤ η
  offset : ‖o-O‖ ≤ κ
  readout : ‖measured-(g*⟪e+q,T (e+p)⟫_ℂ+o)‖ ≤ noise

noncomputable def outcome (t : Trace E) : Disk :=
  let b := destination t.input t.layers
  let r := b.radius + t.tx*t.rx
  ⟨t.G*b.center+t.O, ‖t.G‖*r + t.η*(‖b.center‖+r) + t.κ + t.noise⟩

theorem observed (t : Trace E) : (outcome t).has t.measured := by
  have h := (fold_safe t.layers t.cert t.inside).2
  have leak := aperture t.T t.e t.p t.q t.unit t.eigen t.receive t.transmit
    t.invariant t.passive t.ht t.hr
  let b := destination t.input t.layers
  have e : ‖⟪t.e+t.q,t.T (t.e+t.p)⟫_ℂ - b.center‖ ≤ b.radius + t.tx*t.rx := by
    exact (triangle _ (propagate t.start t.layers) _).trans
      ((add_le_add leak h).trans (le_of_eq (add_comm ..)))
  exact receiver e t.gain t.offset t.readout

variable {I : Type*}

theorem path_covered (ts : I → Trace E) {a : Leaf I}
    (compiled : ∀ i, (outcome (ts i)).radius + ‖(outcome (ts i)).center-(a.disks i).center‖ ≤
      (a.disks i).radius) : Fits a.disks (fun i => (ts i).measured) := by
  intro i
  exact (triangle _ (outcome (ts i)).center _).trans
    ((add_le_add (observed (ts i)) le_rfl).trans (compiled i))

theorem end_to_end (ts : I → Trace E) {a : Leaf I} {leaves : List (Leaf I)}
    {k : Nat} {g : Bool} (used : a ∈ leaves)
    (compiled : ∀ i, (outcome (ts i)).radius + ‖(outcome (ts i)).center-(a.disks i).center‖ ≤
      (a.disks i).radius)
    (gate : a.gate (fun i => (ts i).measured))
    (out : vote g (labelsFor leaves (fun i => (ts i).measured)) = .report k) :
    a.label = k :=
  leaf_safe used (path_covered ts compiled) gate out

end Wave

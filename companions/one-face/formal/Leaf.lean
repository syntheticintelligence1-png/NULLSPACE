import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# What a hidden corner can conceal

The finite core includes every vertex except the hidden corner. A port map
labels the other endpoints of its spokes. There is no injected current at
the corner, so its test voltage is arbitrary and contributes no source work.

All equivalences hold for every injection and the complete set of possible
potentials on the core. This avoids any assumptions about gauges or how a
solution is selected. The corner specializations count labeled edges. In a
simple grid the port map takes distinct values.
-/

noncomputable section
namespace HiddenCorner

/-- Every physical core edge occurs once, in arbitrary orientation. -/
structure Core (V E : Type*) where
  src : E → V
  dst : E → V
  weight : E → ℝ

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  (G : Core V E) (p : I → V)

/-- Bilinear energy of the core without the hidden vertex. -/
def energy (u v : V → ℝ) : ℝ :=
  ∑ e, G.weight e * (u (G.src e) - u (G.dst e)) * (v (G.src e) - v (G.dst e))

def work (b v : V → ℝ) : ℝ := ∑ i, b i * v i

def SolvesCore (b u : V → ℝ) : Prop :=
  ∀ v, energy G u v = work b v

/-- Weak Kirchhoff equations on the core plus one hidden vertex.
    The unknown and test potentials there are z and y respectively. -/
def Solves (g : I → ℝ) (b u : V → ℝ) (z : ℝ) : Prop :=
  ∀ (v : V → ℝ) (y : ℝ),
    energy G u v + (∑ i, g i * (u (p i) - z) * (v (p i) - y)) = work b v

def Extends (g : I → ℝ) (b u : V → ℝ) : Prop :=
  ∃ z, Solves G p g b u z

def Equivalent (g h : I → ℝ) : Prop :=
  ∀ b u, Extends G p g b u ↔ Extends G p h b u

/-- Even an arbitrary readout of the core potentials and the imposed
    currents has the same attainable values in equivalent configurations. -/
theorem same_readout {g h : I → ℝ} (eq : Equivalent G p g h)
    {R : Type*} (read : (V → ℝ) → (V → ℝ) → R) (b : V → ℝ) (r : R) :
    (∃ u, Extends G p g b u ∧ read b u = r) ↔
    (∃ u, Extends G p h b u ∧ read b u = r) := by
  exact exists_congr fun u => and_congr (eq b u) Iff.rfl

/-- One surviving spoke with the indicated conductance. -/
def lone [DecidableEq I] (j : I) (a : ℝ) : I → ℝ :=
  fun i => if i = j then a else 0

/-- Restricting any solution with a single surviving spoke gives a core
    solution. Conversely, setting the corner voltage equal to that of its
    neighbor extends every core solution. -/
theorem leaf_iff [DecidableEq I] (j : I) (a : ℝ) (b u : V → ℝ) :
    Extends G p (lone j a) b u ↔ SolvesCore G b u := by
  constructor
  · rintro ⟨z, hz⟩ v
    simpa [lone, ite_mul] using hz v (v (p j))
  · intro hu
    refine ⟨u (p j), ?_⟩
    intro v y
    simpa [lone, ite_mul] using hu v

/-- Moving the only surviving spoke and changing its conductance leaves
    the complete response relation on the core unchanged. -/
theorem leaf_equivalent [DecidableEq I] (j k : I) (a d : ℝ) :
    Equivalent G p (lone j a) (lone k d) := by
  intro b u
  exact (leaf_iff G p j a b u).trans (leaf_iff G p k d b u).symm

/-- The two deletion sets are different and each contains two spokes.
    With unit initial conductances, deleting precisely the two spokes
    other than 0 or other than 1 produces equivalent circuits. -/
theorem three_spoke_corner (q : Fin 3 → V) :
    (Finset.univ.erase (0 : Fin 3)).card = 2 ∧
    (Finset.univ.erase (1 : Fin 3)).card = 2 ∧
    Finset.univ.erase (0 : Fin 3) ≠ Finset.univ.erase (1 : Fin 3) ∧
    lone (0 : Fin 3) 1 ≠ lone (1 : Fin 3) 1 ∧
    Equivalent G q (lone 0 1) (lone 1 1) := by
  refine ⟨by decide, by decide, by decide, ?_, leaf_equivalent G q 0 1 1 1⟩
  intro h
  have impossible := congrFun h 0
  simp [lone] at impossible

/-- Two spoke conductances, indexed by the two Boolean values. -/
def pair (a d : ℝ) : Bool → ℝ := fun i => if i then a else d

/-- Interchanging two spoke conductances reflects the corner voltage.
    Reflecting the test voltage too preserves the weak equation. -/
theorem reflect (q : Bool → V) (a d : ℝ) (b u : V → ℝ) (z : ℝ)
    (h : Solves G q (pair a d) b u z) :
    Solves G q (pair d a) b u (u (q true) + u (q false) - z) := by
  intro v y
  have hv := h v (v (q true) + v (q false) - y)
  rw [← hv]
  simp only [Fintype.sum_bool, pair, if_true, Bool.false_eq_true, if_false]
  ring

theorem two_spoke_equivalent (q : Bool → V) (a d : ℝ) :
    Equivalent G q (pair a d) (pair d a) := by
  intro b u
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, reflect G q a d b u z hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, reflect G q d a b u z hz⟩

/-- A strictly partial loss on either of the two hidden-corner spokes
    gives different positive configurations with identical data. -/
theorem two_spoke_partial (q : Bool → V) (loss : ℝ) (lo : 0 < loss) (hi : loss < 1) :
    0 < 1 - loss ∧ pair (1 - loss) 1 ≠ pair 1 (1 - loss) ∧
    Equivalent G q (pair (1 - loss) 1) (pair 1 (1 - loss)) := by
  refine ⟨sub_pos.mpr hi, ?_, two_spoke_equivalent G q (1 - loss) 1⟩
  intro h
  have he : 1 - loss = 1 := by simpa [pair] using congrFun h true
  exact (sub_lt_self (1 : ℝ) lo).ne he

end HiddenCorner

#print axioms HiddenCorner.same_readout
#print axioms HiddenCorner.leaf_equivalent
#print axioms HiddenCorner.three_spoke_corner
#print axioms HiddenCorner.two_spoke_partial

import Leaf
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# The one-face unit cube after two openings

The side length is n + 2. Put the hidden corner at the origin and access
the opposite z-face. The oriented edges go in the positive coordinate
directions. A fault set lists the positive orientations of the deleted
undirected edges. The circuit is the unit-weight core plus three spokes
with zero conductance on the opened links.
-/

noncomputable section
namespace HiddenCorner.Cube
open Relation

abbrev Axis (n : ℕ) := Fin (n + 2)
abbrev Pt (n : ℕ) := Axis n × Axis n × Axis n
def O (n : ℕ) : Pt n := (0,0,0)
def far (n : ℕ) : Axis n := Fin.last (n + 1)
def summit (n : ℕ) : Pt n := (far n, far n, far n)

variable {n : ℕ}

/-- One positive unit step. -/
def step (x y : Pt n) : Prop :=
  (y.1.val = x.1.val + 1 ∧ y.2.1 = x.2.1 ∧ y.2.2 = x.2.2) ∨
  (y.1 = x.1 ∧ y.2.1.val = x.2.1.val + 1 ∧ y.2.2 = x.2.2) ∨
  (y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.val = x.2.2.val + 1)

def neighbor (n : ℕ) (i : Fin 3) : Pt n :=
  if i = 0 then (1,0,0) else if i = 1 then (0,1,0) else (0,0,1)

theorem neighbor_injective (n : ℕ) : Function.Injective (neighbor n) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [neighbor] at *

theorem neighbor_ne (n : ℕ) (i : Fin 3) : neighbor n i ≠ O n := by
  fin_cases i <;> simp [neighbor, O]

theorem step_neighbor (n : ℕ) (i : Fin 3) : step (O n) (neighbor n i) := by
  fin_cases i <;> simp [neighbor, O, step]

theorem no_step_to_corner (x : Pt n) : ¬step x (O n) := by
  simp [step, O]

theorem corner_steps (y : Pt n) : step (O n) y ↔ ∃ i, y = neighbor n i := by
  constructor
  · rcases y with ⟨a,b,c⟩
    simp only [step, O, Fin.val_zero, Nat.zero_add]
    rintro (⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩)
    · refine ⟨0, ?_⟩
      simp [neighbor, hb, hc, Fin.ext_iff, ha]
    · refine ⟨1, ?_⟩
      simp [neighbor, ha, hc, Fin.ext_iff, hb]
    · refine ⟨2, ?_⟩
      simp [neighbor, ha, hb, Fin.ext_iff, hc]
  · rintro ⟨i,rfl⟩
    exact step_neighbor n i

/-- The noncorner vertices and all the positive steps between them. -/
abbrev V (n : ℕ) := {x : Pt n // x ≠ O n}
abbrev E (n : ℕ) := {e : V n × V n // step e.1.val e.2.val}
instance (n : ℕ) : Fintype (E n) := Fintype.ofFinite _

def core (n : ℕ) : Core (V n) (E n) where
  src e := e.val.1
  dst e := e.val.2
  weight _ := 1

def ports (n : ℕ) (i : Fin 3) : V n := ⟨neighbor n i, neighbor_ne n i⟩
def spoke (n : ℕ) (i : Fin 3) : Pt n × Pt n := (O n, neighbor n i)
def cuts (n : ℕ) (j : Fin 3) : Finset (Pt n × Pt n) :=
  (Finset.univ.erase j).image (spoke n)

theorem spoke_injective (n : ℕ) : Function.Injective (spoke n) :=
  fun _ _ h => neighbor_injective n (congrArg Prod.snd h)

theorem cuts_card (n : ℕ) (j : Fin 3) : (cuts n j).card = 2 := by
  rw [cuts, Finset.card_image_of_injective _ (spoke_injective n),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem spoke_cut (n : ℕ) (i j : Fin 3) : spoke n i ∈ cuts n j ↔ i ≠ j := by
  simp only [cuts, Finset.mem_image, (spoke_injective n).eq_iff, exists_eq_right,
    Finset.mem_erase, Finset.mem_univ, and_true]

theorem cuts_distinct (n : ℕ) : cuts n 0 ≠ cuts n 1 := by
  intro h
  have h0 := (spoke_cut n 0 1).mpr (by decide)
  rw [← h, spoke_cut] at h0
  exact h0 rfl

/-- Each listed cut is an actual edge of the undamaged cube. -/
theorem cuts_valid (n : ℕ) (j : Fin 3) (e : Pt n × Pt n) (h : e ∈ cuts n j) :
    step e.1 e.2 := by
  rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
  exact step_neighbor n i

def kept (j : Fin 3) (x y : Pt n) : Prop := step x y ∧ (x,y) ∉ cuts n j

def adjacent (j : Fin 3) (x y : Pt n) : Prop := kept j x y ∨ kept j y x

theorem keep_core (j : Fin 3) {x y : Pt n} (hx : x ≠ O n) (hxy : step x y) :
    kept j x y := by
  refine ⟨hxy, ?_⟩
  intro h
  rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
  exact hx (congrArg Prod.fst hi.symm)

theorem keep_spoke (n : ℕ) (j : Fin 3) : kept j (O n) (neighbor n j) :=
  ⟨step_neighbor n j, fun h => (spoke_cut n j j).mp h rfl⟩

/-- The positive steps retained by the cuts are exactly the edges of the
    Kirchhoff core plus the lone surviving spoke. -/
theorem retained_edges (j : Fin 3) (x y : Pt n) :
    kept j x y ↔ (∃ e : E n, ((core n).src e).val = x ∧ ((core n).dst e).val = y) ∨
      (x = O n ∧ y = (ports n j).val) := by
  constructor
  · rintro ⟨s,h⟩
    by_cases hx : x = O n
    · subst x
      obtain ⟨i,rfl⟩ := (corner_steps y).mp s
      have eq : i = j := by
        by_contra ne
        exact h ((spoke_cut n i j).mpr ne)
      exact Or.inr ⟨rfl, by rw [eq]; rfl⟩
    · have hy : y ≠ O n := by
        intro e
        rw [e] at s
        exact no_step_to_corner x s
      exact Or.inl ⟨⟨(⟨x,hx⟩,⟨y,hy⟩),s⟩,rfl,rfl⟩
  · rintro (⟨e,rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact keep_core j e.val.1.property e.property
    · exact keep_spoke n j

/-- An increasing step cannot return to the hidden corner. -/
theorem step_ne {x y : Pt n} (s : step x y) : y ≠ O n := by
  rintro rfl
  exact no_step_to_corner _ s

def remaining (x : Pt n) : ℕ := 3 * (n + 1) - (x.1.val + x.2.1.val + x.2.2.val)

theorem step_decreases {x y : Pt n} (s : step x y) : remaining y < remaining x := by
  unfold remaining
  simp only [step, Fin.ext_iff] at s
  rcases s with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;> omega

theorem up_or_at_top (x : Pt n) : (∃ y, step x y) ∨ x = summit n := by
  rcases x with ⟨a,b,c⟩
  by_cases ha : a.val + 1 < n + 2
  · exact Or.inl ⟨(⟨a.val+1,ha⟩,b,c), Or.inl ⟨rfl,rfl,rfl⟩⟩
  by_cases hb : b.val + 1 < n + 2
  · exact Or.inl ⟨(a,⟨b.val+1,hb⟩,c), Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  by_cases hc : c.val + 1 < n + 2
  · exact Or.inl ⟨(a,b,⟨c.val+1,hc⟩), Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  right
  simp [summit, far, Fin.ext_iff]
  omega

/-- Any noncorner point can reach the opposite corner by increasing steps
    that stay in the core. -/
theorem climb (j : Fin 3) (x : Pt n) (hx : x ≠ O n) :
    ReflTransGen (adjacent j) x (summit n) := by
  induction x using (measure (fun x : Pt n => remaining x)).wf.induction with
  | h x ih =>
    rcases up_or_at_top x with ⟨y,s⟩ | rfl
    · exact ReflTransGen.head (Or.inl (keep_core j hx s)) (ih y (step_decreases s) (step_ne s))
    · exact ReflTransGen.refl

theorem reach_summit (j : Fin 3) (x : Pt n) :
    ReflTransGen (adjacent j) x (summit n) := by
  by_cases h : x = O n
  · subst x
    exact ReflTransGen.head (Or.inl (keep_spoke n j)) (climb j _ (neighbor_ne n j))
  · exact climb j x h

/-- Every pair remains joined, even when one of them is the hidden corner. -/
theorem connected (j : Fin 3) (x y : Pt n) : ReflTransGen (adjacent j) x y := by
  have hs : Symmetric (adjacent (n := n) j) := fun _ _ h => Or.symm h
  exact (reach_summit j x).trans (ReflTransGen.symmetric hs (reach_summit j y))

abbrev Face (n : ℕ) := Axis n × Axis n

def onFace (s : Face n) : V n :=
  ⟨(s.1,s.2,far n), by
    intro h
    have h' : (far n).val = (0 : Axis n).val := congrArg (fun x : Pt n => x.2.2.val) h
    simp [far] at h'⟩

/-- Extend a current pattern from the accessible face by zero elsewhere. -/
def inject (b : Face n → ℝ) (x : V n) : ℝ :=
  if x.val.2.2 = far n then b (x.val.1,x.val.2.1) else 0

/-- All attainable voltages on the accessible face for a prescribed load.
    The current at the hidden corner is zero by the definition of Extends. -/
def FaceData (j : Fin 3) (b v : Face n → ℝ) : Prop :=
  ∃ u, Extends (core n) (ports n) (lone j 1) (inject b) u ∧ (fun s => u (onFace s)) = v

theorem equal_face_data (i j : Fin 3) (b v : Face n → ℝ) :
    FaceData i b v ↔ FaceData j b v :=
  same_readout (core n) (ports n) (leaf_equivalent (core n) (ports n) i j 1 1)
    (fun _ u s => u (onFace s)) (inject b) v

/-- For every side length n+2 there are two distinct sets of two actual
    openings. Both damaged cubes are connected and have identical face
    response relations under every imposed current pattern. -/
theorem cube_obstruction (n : ℕ) :
    (cuts n 0).card = 2 ∧ (cuts n 1).card = 2 ∧ cuts n 0 ≠ cuts n 1 ∧
    (∀ j, ∀ e ∈ cuts n j, step e.1 e.2) ∧
    (∀ j, ∀ x y : Pt n, ReflTransGen (adjacent j) x y) ∧
    (∀ b v : Face n → ℝ, FaceData 0 b v ↔ FaceData 1 b v) :=
  ⟨cuts_card n 0, cuts_card n 1, cuts_distinct n, cuts_valid n, fun j => connected j,
    equal_face_data 0 1⟩

end HiddenCorner.Cube

#print axioms HiddenCorner.Cube.retained_edges
#print axioms HiddenCorner.Cube.cube_obstruction

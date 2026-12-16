import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common transcripts for adaptive experiments

A deterministic policy selects the next drive from all previous drives
and outputs, stored most recent first. The response relation may encode
meter noise or modeling uncertainty. The contact histories are private
to the two scenarios and need not be equal.

The hypothesis is about the same pair of bodies under every drive.
This file does not establish that hypothesis for an electrode model.
-/

noncomputable section
namespace Adaptive

abbrev History (D Y : Type*) := List (D × Y)

variable {X D C Y : Type*}

/-- Each application uses an admissible contact, chooses the drive from
the past transcript, and emits an allowed reading. -/
inductive Run (A : X → C → Prop) (R : X → D → C → Y → Prop)
    (policy : History D Y → D) (x : X) : History D Y → List C → Prop
  | empty : Run A R policy x [] []
  | next {h : History D Y} {cs : List C} {z : C} {y : Y}
      (past : Run A R policy x h cs) (allowed : A x z)
      (answer : R x (policy h) z y) :
      Run A R policy x ((policy h,y) :: h) (z :: cs)

/-- In each scenario the contact may be chosen again for a new drive,
subject to membership in a fixed admissible set for that scenario. -/
def Covered (A : X → C → Prop) (R : X → D → C → Y → Prop) (x x' : X) : Prop :=
  ∀ d, ∃ y z z', A x z ∧ A x' z' ∧ R x d z y ∧ R x' d z' y

variable {A : X → C → Prop} {R : X → D → C → Y → Prop}
    {policy : History D Y → D} {x x' : X}

theorem Run.lengths {h : History D Y} {cs : List C} (r : Run A R policy x h cs) :
    h.length = cs.length := by
  induction r with
  | empty => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

theorem Run.contacts {h : History D Y} {cs : List C} (r : Run A R policy x h cs) :
    ∀ z ∈ cs, A x z := by
  induction r with
  | empty => simp
  | next _ hz _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact hz
    · exact ih v h

/-- A common fixed pair that works for every single drive works for a
finite sequence selected adaptively on previous observations. -/
theorem same_history (cover : Covered A R x x')
    (choose : History D Y → D) (n : ℕ) :
    ∃ (h : History D Y) (cs ds : List C), h.length = n ∧
      Run A R choose x h cs ∧ Run A R choose x' h ds := by
  induction n with
  | zero => exact ⟨[],[],[],rfl,Run.empty,Run.empty⟩
  | succ n ih =>
    obtain ⟨h,cs,ds,hlen,hx,hx'⟩ := ih
    obtain ⟨y,z,z',hz,hz',hy,hy'⟩ := cover (choose h)
    exact ⟨(choose h,y)::h,z::cs,z'::ds,congrArg Nat.succ hlen,
      hx.next hz hy,hx'.next hz' hy'⟩

/-- The decoder sees the entire common history. It cannot be closer than
half the pair separation to both true states on that transcript. -/
theorem worst_error [MetricSpace X] (cover : Covered A R x x')
    (choose : History D Y → D) (decode : History D Y → X) (n : ℕ) :
    ∃ (h : History D Y) (cs ds : List C), h.length = n ∧
      Run A R choose x h cs ∧ Run A R choose x' h ds ∧
      dist x x' / 2 ≤ max (dist x (decode h)) (dist x' (decode h)) := by
  obtain ⟨h,cs,ds,hlen,hx,hx'⟩ := same_history cover choose n
  refine ⟨h,cs,ds,hlen,hx,hx',?_⟩
  have h1 := dist_triangle_right x x' (decode h)
  have h2 := le_max_left (dist x (decode h)) (dist x' (decode h))
  have h3 := le_max_right (dist x (decode h)) (dist x' (decode h))
  linarith only [h1,h2,h3]

section Drift
variable {I : Type*}

/-- For a multiplicative box [(1−ω)b,b], every pair of permitted
contacts meets the relative drift requirement, including b=0. -/
def box (ω : ℝ) (b : X → I → ℝ) (x : X) (z : I → ℝ) : Prop :=
  ∀ i, (1-ω)*b x i ≤ z i ∧ z i ≤ b x i

theorem relative {ω l u a : ℝ} (hω : ω ≤ 1)
    (hl : (1-ω)*a ≤ l) (hl' : l ≤ a)
    (hu : (1-ω)*a ≤ u) (hu' : u ≤ a) :
    |l-u| ≤ ω * max l u := by
  have h := mul_le_mul_of_nonneg_left (max_le hl' hu') (sub_nonneg.mpr hω)
  rw [abs_le]
  constructor
  · linarith only [h,hl,le_max_right l u]
  · linarith only [h,hu,le_max_left l u]

theorem relative_history {ω : ℝ} (hω : ω ≤ 1) {b : X → I → ℝ}
    {response : X → D → (I → ℝ) → Y → Prop}
    {h : History D Y} {cs : List (I → ℝ)}
    (r : Run (box ω b) response policy x h cs) :
    ∀ z ∈ cs, ∀ w ∈ cs, ∀ i, |z i-w i| ≤ ω*max (z i) (w i) := by
  intro z hz w hw i
  have h1 := r.contacts z hz i
  have h2 := r.contacts w hw i
  exact relative hω h1.1 h1.2 h2.1 h2.2

end Drift

/-!
A finite example checks the order of quantifiers. There are four bodies
(phase, bit) and three queries. The first query can read phase. Each
of the other queries reads bit only for the matching phase. Every fixed
pair of queries has a collision, but feedback recovers both bits.
-/
namespace Example

abbrev Body := Bool × Bool
abbrev Query := Option Bool

def observe (x : Body) : Query → Bool
  | none => x.1
  | some b => if x.1 = b then x.2 else false

def feedback : History Query Bool → Query
  | [] => none
  | (_,y)::_ => some y

def decoder : History Query Bool → Body
  | (_,second)::(_,first)::_ => (first,second)
  | _ => (false,false)

def answer (b : Body) (q : Query) (_ : Unit) (y : Bool) : Prop := y = observe b q

theorem fixed_collision (p q : Query) :
    ∃ x y, x ≠ y ∧ observe x p = observe y p ∧ observe x q = observe y q := by
  cases p with
  | none =>
    cases q with
    | none => exact ⟨(false,false),(false,true),by decide,rfl,rfl⟩
    | some v =>
      refine ⟨(!v,false),(!v,true),by simp,rfl,?_⟩
      cases v <;> rfl
  | some u =>
    cases q with
    | none =>
      refine ⟨(!u,false),(!u,true),by simp,?_,rfl⟩
      cases u <;> rfl
    | some v =>
      exact ⟨(false,false),(true,false),by decide,by simp [observe],by simp [observe]⟩

theorem feedback_exact (x : Body) {h : History Query Bool} {cs : List Unit}
    (r : Run (fun _ _ => True) answer feedback x h cs) (len : h.length = 2) :
    decoder h = x := by
  cases r with
  | empty => simp at len
  | next past _ hr =>
    cases past with
    | empty => simp at len
    | next prior _ hm =>
      cases prior with
      | empty =>
        unfold answer at hr hm
        subst_vars
        simp [decoder,feedback,observe]
      | next => simp at len

theorem feedback_run (x : Body) :
    ∃ h cs, h.length = 2 ∧ Run (fun _ _ => True) answer feedback x h cs := by
  refine ⟨[(some x.1,x.2),(none,x.1)],[(),()],rfl,?_⟩
  apply Run.next (policy:=feedback) (h:=[(none,x.1)]) (z:=()) (y:=x.2)
  · exact Run.next (policy:=feedback) (h:=[]) (z:=()) (y:=x.1) Run.empty trivial rfl
  · trivial
  · simp [feedback,answer,observe]

end Example
end Adaptive

#print axioms Adaptive.same_history
#print axioms Adaptive.worst_error
#print axioms Adaptive.relative_history
#print axioms Adaptive.Example.fixed_collision
#print axioms Adaptive.Example.feedback_exact
#print axioms Adaptive.Example.feedback_run

import Std

/-!
# A fail-closed integer box decoder

A row is an outer enclosure of *all* readings from a latent set. Its bands
must already include every relevant error except the optional common
integer slack q. A row's label is a hypothesis, not a clinical assertion.
-/
namespace Triage

/-- H and I are the only reportable labels. Other can veto either one. -/
inductive Label where
  | H | I | Other
  deriving DecidableEq, Repr

structure Band where
  center : Int
  radius : Nat
  deriving Repr

/-- The inequalities are inclusive at both endpoints. -/
def inside (b : Band) (q : Nat) (v : Int) : Bool :=
  decide (b.center - (b.radius : Int) - q ≤ v ∧ v ≤ b.center + b.radius + q)

/-- Length mismatch always rejects. -/
def fits (q : Nat) : List Band → List Int → Bool
  | [], [] => true
  | b :: bs, v :: vs => inside b q v && fits q bs vs
  | _, _ => false

/-- Smallest common integer inflation making two scalar intervals meet. -/
def slack (a b : Band) : Nat :=
  ((a.center - b.center).natAbs - (a.radius + b.radius) + 1) / 2

theorem band_meet (a b : Band) (q : Nat) :
    (∃ v, inside a q v = true ∧ inside b q v = true) ↔ slack a b ≤ q := by
  simp only [inside, decide_eq_true_eq, slack]
  constructor
  · rintro ⟨v, ha, hb⟩
    omega
  · intro h
    refine ⟨max (a.center - a.radius - (q : Int)) (b.center - b.radius - (q : Int)), ?_⟩
    omega

/-- Only used for equal lengths. -/
def critical : List Band → List Band → Nat
  | a :: as, b :: bs => max (slack a b) (critical as bs)
  | _, _ => 0

/-- Exact collision threshold, including parity, ties, and length mismatch. -/
theorem common_iff (as bs : List Band) (q : Nat) :
    (∃ y, fits q as y = true ∧ fits q bs y = true) ↔
      as.length = bs.length ∧ critical as bs ≤ q := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨fun _ => ⟨rfl, Nat.zero_le q⟩, fun _ => ⟨[], rfl, rfl⟩⟩
    | cons b bs =>
      constructor
      · rintro ⟨(_|⟨v, vs⟩), hx, hy⟩ <;> simp [fits] at *
      · simp
  | cons a as ih =>
    cases bs with
    | nil =>
      constructor
      · rintro ⟨(_|⟨v, vs⟩), hx, hy⟩ <;> simp [fits] at *
      · simp
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq, critical, Nat.max_le]
      constructor
      · rintro ⟨(_|⟨v, vs⟩), hx, hy⟩
        · simp [fits] at hx
        simp only [fits, Bool.and_eq_true] at hx hy
        have ht := (ih bs).mp ⟨vs, hx.2, hy.2⟩
        exact ⟨ht.1, (band_meet a b q).mp ⟨v, hx.1, hy.1⟩, ht.2⟩
      · rintro ⟨hl, h, ht⟩
        obtain ⟨v, ha, hb⟩ := (band_meet a b q).mpr h
        obtain ⟨vs, hx, hy⟩ := (ih bs).mpr ⟨hl, ht⟩
        exact ⟨v :: vs, by simp [fits, ha, hx], by simp [fits, hb, hy]⟩

/-- A closed coordinate box in the chosen integer spatial units. -/
structure Box3 where
  x : Band
  y : Band
  z : Band
  deriving Repr

abbrev Point3 := Int × Int × Int

def contains (b : Box3) (p : Point3) : Bool :=
  inside b.x 0 p.1 && inside b.y 0 p.2.1 && inside b.z 0 p.2.2

structure Row where
  label : Label
  data : List Band
  region : Option Box3
  deriving Repr

def survivors (rows : List Row) (q : Nat) (y : List Int) : List Row :=
  rows.filter (fun r => fits q r.data y)

def unanimous : List Row → Option Label
  | [] => none
  | r :: rs =>
    if r.label ≠ .Other ∧ rs.all (fun u => decide (u.label = r.label)) = true
    then some r.label else none

/-- The row order has no effect on a positive decision. -/
def classify (rows : List Row) (q : Nat) (y : List Int) : Option Label :=
  unanimous (survivors rows q y)

def regions (rows : List Row) (q : Nat) (y : List Int) : List Box3 :=
  (survivors rows q y).filterMap Row.region

theorem unanimous_iff (rs : List Row) (l : Label) :
    unanimous rs = some l ↔
      rs ≠ [] ∧ l ≠ .Other ∧ ∀ u ∈ rs, u.label = l := by
  cases rs with
  | nil => simp [unanimous]
  | cons r rs =>
    simp only [unanimous, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      split at h
      · next hh =>
          have he := Option.some.inj h
          subst l
          refine ⟨by simp, hh.1, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | htail
          · rfl
          · exact hh.2 u htail
      · contradiction
    · rintro ⟨_, hl, ha⟩
      have hr := ha r (List.mem_cons_self ..)
      rw [hr, if_pos]
      exact ⟨hl, fun u hu => ha u (List.mem_cons_of_mem r hu)⟩

theorem survivor_iff (rows : List Row) (q : Nat) (y : List Int) (r : Row) :
    r ∈ survivors rows q y ↔ r ∈ rows ∧ fits q r.data y = true :=
  List.mem_filter

/-- The exact evidence required for either report. -/
theorem classify_iff (rows : List Row) (q : Nat) (y : List Int) (l : Label) :
    classify rows q y = some l ↔
      (∃ r ∈ rows, fits q r.data y = true) ∧ l ≠ .Other ∧
        ∀ r ∈ rows, fits q r.data y = true → r.label = l := by
  have nonempty (s : List Row) : s ≠ [] ↔ ∃ r, r ∈ s := by
    cases s with
    | nil => simp
    | cons r rs => exact ⟨fun _ => ⟨r, List.mem_cons_self ..⟩, fun _ => by simp⟩
  simp only [classify, unanimous_iff, nonempty, survivor_iff, and_imp]

variable {rows : List Row} {q : Nat} {y : List Int} {l : Label} {r : Row}

/-- Physical coverage is a premise, not inferred from the software. -/
theorem decision_sound (present : r ∈ rows) (covered : fits q r.data y = true)
    (report : classify rows q y = some l) : r.label = l :=
  ((classify_iff ..).mp report).2.2 r present covered

theorem no_H_to_I (present : r ∈ rows) (covered : fits q r.data y = true)
    (truth : r.label = .H) : classify rows q y ≠ some .I := by
  intro report
  have h := decision_sound present covered report
  rw [truth] at h
  contradiction

theorem location_covered {b : Box3} {p : Point3}
    (present : r ∈ rows) (covered : fits q r.data y = true)
    (placed : r.region = some b) (hp : contains b p = true) :
    ∃ t ∈ regions rows q y, contains t p = true :=
  ⟨b, List.mem_filterMap.mpr ⟨r, (survivor_iff ..).mpr ⟨present, covered⟩, placed⟩, hp⟩

/-- A deterministic classifier is safe on every point in every supplied box. -/
def Safe (D : List Int → Option Label) (rows : List Row) (q : Nat) : Prop :=
  ∀ r ∈ rows, ∀ y, fits q r.data y = true → ∀ l, D y = some l → r.label = l

theorem kernel_safe (rows : List Row) (q : Nat) : Safe (classify rows q) rows q :=
  fun _ hr _ hy _ hd => decision_sound hr hy hd

theorem forced_abstention {D : List Int → Option Label} {a b : Row}
    (hs : Safe D rows q) (ha : a ∈ rows) (hb : b ∈ rows) (diff : a.label ≠ b.label)
    (ya : fits q a.data y = true) (yb : fits q b.data y = true) : D y = none := by
  cases h : D y with
  | none => rfl
  | some l => exact False.elim (diff ((hs a ha y ya l h).trans (hs b hb y yb l h).symm))

/-- A collision forces abstention for every safe rule, even a different decoder. -/
theorem obstruction {a b : Row}
    (ha : a ∈ rows) (hb : b ∈ rows) (diff : a.label ≠ b.label)
    (dim : a.data.length = b.data.length) (enough : critical a.data b.data ≤ q) :
    ∃ y, fits q a.data y = true ∧ fits q b.data y = true ∧
      ∀ D, Safe D rows q → D y = none := by
  obtain ⟨y, ya, yb⟩ := (common_iff ..).mpr ⟨dim, enough⟩
  exact ⟨y, ya, yb, fun _ h => forced_abstention h ha hb diff ya yb⟩

/-- Exact uniform reportability of a given reportable row, within the box model. -/
theorem uniform_iff (present : r ∈ rows) (allowed : r.label ≠ .Other) (q : Nat) :
    (∀ y, fits q r.data y = true → classify rows q y = some r.label) ↔
    (∀ b ∈ rows, r.label ≠ b.label → r.data.length = b.data.length →
       q < critical r.data b.data) := by
  constructor
  · intro h b hb hd hdims
    apply Nat.lt_of_not_le
    intro hq
    obtain ⟨y, hy, _, hnone⟩ := obstruction present hb hd hdims hq
    have bad := hnone _ (kernel_safe rows q)
    rw [h y hy] at bad
    contradiction
  · intro sep y hy
    apply (classify_iff ..).mpr
    refine ⟨⟨r, present, hy⟩, allowed, ?_⟩
    intro b hb hby
    have h := (common_iff r.data b.data q).mp ⟨y, hy, hby⟩
    by_cases he : r.label = b.label
    · exact he.symm
    · exact False.elim (Nat.not_lt_of_ge h.2 (sep b hb he h.1))

end Triage

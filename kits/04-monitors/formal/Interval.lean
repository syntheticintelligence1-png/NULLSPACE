import Std
/-!
# Product intervals and fault-count control

Zero is the intact code. Each nonzero code counts as one faulty location.
All tests use unbounded integers. Every endpoint is inclusive.
-/
namespace Industrial

structure Band where
  lo : Int
  hi : Int
  code : Nat
  deriving Repr

structure Site where
  y : Int
  bands : List Band
  deriving Repr

def Band.covers (b : Band) (y : Int) : Prop := b.lo ≤ y ∧ y ≤ b.hi

def candidates (s : Site) : List Nat :=
  (s.bands.filter (fun b => decide (b.lo ≤ s.y ∧ s.y ≤ b.hi))).map Band.code

theorem member_iff (s : Site) (k : Nat) :
    k ∈ candidates s ↔ ∃ b ∈ s.bands, b.covers s.y ∧ b.code = k := by
  simp [candidates, Band.covers, and_assoc]

def matchesAll : List Site → List Nat → Prop
  | [], [] => True
  | s :: ss, k :: ks => k ∈ candidates s ∧ matchesAll ss ks
  | _, _ => False

def cost (k : Nat) : Nat := if k = 0 then 0 else 1

def faults : List Nat → Nat
  | [] => 0
  | k :: ks => cost k + faults ks

/-- Pick an intact label whenever it is present. -/
def pick (xs : List Nat) : Nat := if 0 ∈ xs then 0 else xs.headD 0

theorem pick_mem {xs : List Nat} (h : xs ≠ []) : pick xs ∈ xs := by
  unfold pick
  split
  · assumption
  · cases xs with
    | nil => contradiction
    | cons x xs => exact List.mem_cons_self ..

theorem pick_min {xs : List Nat} {k : Nat} (h : k ∈ xs) :
    cost (pick xs) ≤ cost k := by
  by_cases hk : k = 0
  · subst k
    simp [pick,h]
  · unfold cost
    rw [if_neg hk]
    split <;> decide

def best (ss : List Site) : List Nat := ss.map (fun s => pick (candidates s))

def emptySite (ss : List Site) : Bool :=
  ss.any (fun s => (candidates s).isEmpty)

theorem best_fits {ss : List Site} (h : emptySite ss = false) :
    matchesAll ss (best ss) := by
  induction ss with
  | nil => trivial
  | cons s ss ih =>
    have h' : candidates s ≠ [] ∧ emptySite ss = false := by
      simpa [emptySite] using h
    exact ⟨pick_mem h'.1, ih h'.2⟩

theorem best_min {ss : List Site} {ks : List Nat} (h : matchesAll ss ks) :
    emptySite ss = false ∧ faults (best ss) ≤ faults ks := by
  induction ss generalizing ks with
  | nil =>
    cases ks with
    | nil => exact ⟨rfl, Nat.le_refl _⟩
    | cons k ks => contradiction
  | cons s ss ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨hm,ht⟩ : k ∈ candidates s ∧ matchesAll ss ks := h
      obtain ⟨ok,low⟩ := ih ht
      have ne : candidates s ≠ [] := by intro eq; simp [eq] at hm
      exact ⟨by simp [emptySite] at ok ⊢; exact ⟨ne,ok⟩,
        Nat.add_le_add (pick_min hm) low⟩

def viable (ss : List Site) (cap : Nat) (ks : List Nat) : Prop :=
  matchesAll ss ks ∧ faults ks ≤ cap

def impossible (ss : List Site) (cap : Nat) : Bool :=
  emptySite ss || decide (cap < faults (best ss))

theorem possible_iff (ss : List Site) (cap : Nat) :
    impossible ss cap = false ↔ ∃ ks, viable ss cap ks := by
  simp only [impossible, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · rintro ⟨he,hc⟩
    exact ⟨best ss, best_fits he, hc⟩
  · rintro ⟨ks,hf,hc⟩
    have p := best_min hf
    exact ⟨p.1, Nat.le_trans p.2 hc⟩

/-- With no budget left, an alternative cannot increase local cost. -/
def uniqueSite (tight : Bool) (s : Site) : Bool :=
  let p := pick (candidates s)
  (candidates s).all (fun k => decide (k = p) || (tight && decide (cost p < cost k)))

inductive Verdict where
  | invalid
  | outside
  | ambiguous
  | report (codes : List Nat)
  deriving Repr, DecidableEq

def classify (guardOK : Bool) (ss : List Site) (cap : Nat) : Verdict :=
  if !guardOK then .invalid
  else if impossible ss cap then .outside
  else if ss.all (uniqueSite (decide (faults (best ss) = cap))) then .report (best ss)
  else .ambiguous

theorem outside_iff (ss : List Site) (cap : Nat) :
    classify true ss cap = .outside ↔ ¬∃ ks, viable ss cap ks := by
  rw [← possible_iff]
  unfold classify
  cases impossible ss cap <;> simp
  split <;> simp

theorem local_same {s : Site} {k : Nat} {tight : Bool}
    (m : k ∈ candidates s) (u : uniqueSite tight s = true)
    (e : tight = true → cost k ≤ cost (pick (candidates s))) :
    k = pick (candidates s) := by
  have h := (List.all_eq_true.mp u) k m
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.elim id (fun a => (Nat.not_lt_of_ge (e a.1) a.2).elim)

theorem all_same {ss : List Site} {ks : List Nat} {tight : Bool}
    (m : matchesAll ss ks) (u : ss.all (uniqueSite tight) = true)
    (e : tight = true → faults ks ≤ faults (best ss)) :
    ks = best ss := by
  induction ss generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks => contradiction
  | cons s ss ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨hm,ht⟩ : k ∈ candidates s ∧ matchesAll ss ks := m
      have u' : uniqueSite tight s = true ∧ ss.all (uniqueSite tight) = true := by
        simpa using u
      have ml := pick_min hm
      have mt := (best_min ht).2
      have h : tight = true → cost k + faults ks ≤
          cost (pick (candidates s)) + faults (best ss) := e
      have h1 := local_same hm u'.1 (fun hh => by specialize h hh; omega)
      have h2 := ih ht u'.2 (fun hh => by specialize h hh; omega)
      rw [h1,h2]; rfl

theorem sound {ss : List Site} {ks reported : List Nat} {cap : Nat} {g : Bool}
    (m : viable ss cap ks) (v : classify g ss cap = .report reported) :
    reported = ks := by
  have ok := (possible_iff ss cap).mpr ⟨ks,m⟩
  cases g with
  | false => simp [classify] at v
  | true =>
    simp only [classify, Bool.not_true, Bool.false_eq_true, if_false, ok] at v
    split at v
    · rename_i u
      have h := all_same m.1 u (fun h => (decide_eq_true_eq.mp h) ▸ m.2)
      exact (Verdict.report.inj v).symm.trans h.symm
    · contradiction

end Industrial

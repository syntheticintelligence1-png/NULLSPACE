import Overlap
/-! An executable vote over accepted leaves. Each label may occur many times. -/
namespace Wave
inductive Verdict where
  | invalid
  | outside
  | ambiguous
  | report (label : Nat)
  deriving Repr, DecidableEq

def vote (guardOK : Bool) (labels : List Nat) : Verdict :=
  if !guardOK then .invalid else
    match labels with
    | [] => .outside
    | a::as => if as.all (fun k => decide (k=a)) then .report a else .ambiguous

theorem vote_sound {guardOK : Bool} {labels : List Nat} {a b : Nat}
    (present : a ∈ labels) (answer : vote guardOK labels = .report b) : a = b := by
  cases guardOK
  · contradiction
  cases labels with
  | nil => contradiction
  | cons x xs =>
    simp only [vote,Bool.not_true,Bool.false_eq_true,if_false] at answer
    split at answer
    · rename_i ok
      have h := Verdict.report.inj answer
      rcases List.mem_cons.mp present with he|hm
      · exact he.trans h
      · exact (decide_eq_true_eq.mp (List.all_eq_true.mp ok a hm)).trans h
    · contradiction

theorem vote_complete {labels : List Nat} {a : Nat} (present : a ∈ labels)
    (unanimous : ∀ b ∈ labels, b = a) : vote true labels = .report a := by
  cases labels with
  | nil => contradiction
  | cons b bs =>
    have q := unanimous b (List.mem_cons_self ..)
    subst b
    have h : bs.all (fun k => decide (k=a)) = true :=
      List.all_eq_true.mpr (fun k m => decide_eq_true_eq.mpr
        (unanimous k (List.mem_cons_of_mem _ m)))
    simp [vote,h]

theorem empty_iff (labels : List Nat) : vote true labels = .outside ↔ labels = [] := by
  cases labels with
  | nil => simp [vote]
  | cons a as => simp [vote]; split <;> simp

theorem mixed_iff (labels : List Nat) :
    vote true labels = .ambiguous ↔ ∃ a ∈ labels, ∃ b ∈ labels, a ≠ b := by
  cases labels with
  | nil => simp [vote]
  | cons x xs =>
    constructor
    · intro h
      have hn : ¬∀ k ∈ x::xs, k=x := fun all =>
        by rw [vote_complete (List.mem_cons_self ..) all] at h; contradiction
      obtain ⟨k,hk⟩ := Classical.not_forall.mp hn
      have km := Classical.byContradiction (fun notm => hk (fun m => (notm m).elim))
      exact ⟨k,km,x,List.mem_cons_self ..,fun eq => hk (fun _ => eq)⟩
    · rintro ⟨a,ha,b,hb,diff⟩
      cases h : vote true (x::xs) with
      | invalid => simp [vote] at h; split at h <;> contradiction
      | outside => exact (List.cons_ne_nil _ _ ((empty_iff _).mp h)).elim
      | report k => exact (diff ((vote_sound ha h).trans (vote_sound hb h).symm)).elim
      | ambiguous => rfl

variable {I : Type*}
structure Leaf (I : Type*) where
  label : Nat
  disks : I → Disk
  gate : (I → ℂ) → Prop

def accepts (a : Leaf I) (z : I → ℂ) : Prop := Fits a.disks z ∧ a.gate z

noncomputable def labelsFor (leaves : List (Leaf I)) (z : I → ℂ) : List Nat :=
  open Classical in
  (leaves.filter (fun a => decide (accepts a z))).map Leaf.label

theorem labels_iff {leaves : List (Leaf I)} {z : I → ℂ} {k : Nat} :
    k ∈ labelsFor leaves z ↔ ∃ a ∈ leaves, accepts a z ∧ a.label = k := by
  classical
  simp [labelsFor, and_assoc]

theorem rejected_iff (leaves : List (Leaf I)) (z : I → ℂ) :
    vote true (labelsFor leaves z) = .outside ↔ ∀ a ∈ leaves, ¬accepts a z := by
  rw [empty_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h a ha k
    exact h a.label (labels_iff.mpr ⟨a,ha,k,rfl⟩)
  · intro h k m
    obtain ⟨a,ha,hk,_⟩ := labels_iff.mp m
    exact h a ha hk

theorem leaf_safe {leaves : List (Leaf I)} {a : Leaf I} {z : I → ℂ} {g : Bool} {k : Nat}
    (used : a ∈ leaves) (fit : Fits a.disks z) (gate : a.gate z)
    (out : vote g (labelsFor leaves z) = .report k) : a.label = k :=
  vote_sound (labels_iff.mpr ⟨a,used,⟨fit,gate⟩,rfl⟩) out

theorem uniform_report {leaves : List (Leaf I)} {a : Leaf I} {z : I → ℂ}
    (used : a ∈ leaves) (fit : Fits a.disks z) (gate : a.gate z)
    (gaps : ∀ b ∈ leaves, b.label ≠ a.label → b.gate z →
      ∃ i, (a.disks i).radius + (b.disks i).radius <
        ‖(a.disks i).center - (b.disks i).center‖) :
    vote true (labelsFor leaves z) = .report a.label := by
  refine vote_complete (labels_iff.mpr ⟨a,used,⟨fit,gate⟩,rfl⟩) ?_
  intro k hk
  obtain ⟨b,hb,hc,rfl⟩ := labels_iff.mp hk
  by_contra h
  obtain ⟨_,sep⟩ := gaps b hb h hc.2
  exact separates sep fit hc.1

/-- Integer tick-coordinate disk membership using no square root. -/
def diskTest (x y a b : ℤ) (r : ℕ) : Bool :=
  decide ((x-a)^2+(y-b)^2 ≤ (r:ℤ)^2)

theorem diskTest_iff {z w : ℂ} {x y a b : ℤ} {r : ℕ}
    (hx : z.re = x) (hy : z.im = y) (ha : w.re = a) (hb : w.im = b) :
    diskTest x y a b r = true ↔ ‖z-w‖ ≤ (r:ℝ) := by
  rw [diskTest,decide_eq_true_eq,← Int.cast_le (R := ℝ),
    ← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _),
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hx,hy,ha,hb]
  simp [sq]

theorem same_label_example : vote true [2,2,2] = .report 2 := by decide
theorem competing_labels_example : vote true [2,2,3] = .ambiguous := by decide
theorem boundary_example : diskTest 3 4 0 0 5 = true := by decide

end Wave

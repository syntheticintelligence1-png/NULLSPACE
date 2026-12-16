import Interval

namespace Industrial

/-- If an alternative is affordable, replace only that coordinate. -/
theorem not_unique_alt {ss : List Site} {tight : Bool}
    (ok : emptySite ss = false) (u : ss.all (uniqueSite tight) = false) :
    ∃ ks, matchesAll ss ks ∧ ks ≠ best ss ∧
       faults ks ≤ faults (best ss) + (if tight then 0 else 1) := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    have all := best_fits ok
    have pm : pick (candidates s) ∈ candidates s ∧ matchesAll ss (best ss) := all
    have ok' := (best_min pm.2).1
    by_cases h : uniqueSite tight s = true
    · have u' : ss.all (uniqueSite tight) = false := by simpa [h] using u
      obtain ⟨ks,hk,hn,hc⟩ := ih ok' u'
      refine ⟨pick (candidates s) :: ks, ⟨pm.1,hk⟩, ?_, ?_⟩
      · intro hEq
        exact hn (List.cons.inj hEq).2
      · change cost (pick (candidates s)) + faults ks ≤
          cost (pick (candidates s)) + faults (best ss) + _
        omega
    · simp only [uniqueSite, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true] at h
      obtain ⟨k,hk⟩ := Classical.not_forall.mp h
      have km := Classical.byContradiction (fun hn => hk (fun m => (hn m).elim))
      have kn := fun hEq => hk (fun _ => Or.inl hEq)
      have kc : cost k ≤ cost (pick (candidates s)) + (if tight then 0 else 1) := by
        cases ht : tight with
        | true =>
          have hle : cost k ≤ cost (pick (candidates s)) :=
            Nat.le_of_not_lt (fun hlt => hk (fun _ => Or.inr ⟨ht,hlt⟩))
          simpa using hle
        | false =>
          have h1 : cost k ≤ 1 := by unfold cost; split <;> decide
          simp; omega
      refine ⟨k :: best ss, ⟨km,pm.2⟩, ?_, ?_⟩
      · intro hEq
        exact kn (List.cons.inj hEq).1
      · change cost k + faults (best ss) ≤
          cost (pick (candidates s)) + faults (best ss) + _
        omega

theorem ambiguous_iff (ss : List Site) (cap : Nat) :
    classify true ss cap = .ambiguous ↔
      ∃ a b, viable ss cap a ∧ viable ss cap b ∧ a ≠ b := by
  constructor
  · intro v
    have he : impossible ss cap = false := by
      cases h : impossible ss cap
      · rfl
      · simp [classify,h] at v
    have hu : ss.all (uniqueSite (decide (faults (best ss) = cap))) = false := by
      cases h : ss.all (uniqueSite (decide (faults (best ss) = cap)))
      · rfl
      · simp [classify,h,he] at v
    simp only [impossible, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at he
    obtain ⟨ks,hm,hn,hc⟩ := not_unique_alt he.1 hu
    refine ⟨ks,best ss,⟨hm,?_⟩,⟨best_fits he.1,he.2⟩,hn⟩
    split at hc <;> simp at * <;> omega
  · rintro ⟨a,b,ha,hb,ne⟩
    cases h : classify true ss cap with
    | report ks => exact (ne ((sound ha h).symm.trans (sound hb h))).elim
    | outside => exact ((outside_iff ss cap).mp h ⟨a,ha⟩).elim
    | invalid =>
      have ok := (possible_iff ss cap).mpr ⟨a,ha⟩
      simp [classify,ok] at h
      split at h <;> contradiction
    | ambiguous => rfl

theorem complete {ss : List Site} {cap : Nat} {truth : List Nat}
    (h : viable ss cap truth) (u : ∀ x, viable ss cap x → x = truth) :
    classify true ss cap = .report truth := by
  cases hc : classify true ss cap with
  | invalid =>
    have ok := (possible_iff ss cap).mpr ⟨truth,h⟩
    simp [classify,ok] at hc
    split at hc <;> contradiction
  | outside => exact ((outside_iff ss cap).mp hc ⟨truth,h⟩).elim
  | ambiguous =>
    obtain ⟨a,b,ha,hb,ne⟩ := (ambiguous_iff ss cap).mp hc
    exact (ne ((u a ha).trans (u b hb).symm)).elim
  | report ks => exact congrArg Verdict.report (sound h hc)

/-- Pointwise uniqueness of all coordinates is sufficient. -/
theorem separated {ss : List Site} {ks : List Nat} {cap : Nat}
    (m : viable ss cap ks)
    (u : ∀ s ∈ ss, ∀ j ∈ candidates s, ∀ k ∈ candidates s, j = k) :
    classify true ss cap = .report ks := by
  apply complete m
  intro x hx
  have h : ss.all (uniqueSite false) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    apply List.all_eq_true.mpr
    intro k hk
    have ne : candidates s ≠ [] := by intro he; simp [he] at hk
    simp [u s hs k hk _ (pick_mem ne)]
  exact (all_same hx.1 h (by simp)).trans (all_same m.1 h (by simp)).symm

/-- Unique inference under an unrestricted local model, then reject if over cap. -/
theorem excess {ss : List Site} {ks : List Nat} {cap : Nat}
    (m : matchesAll ss ks) (over : cap < faults ks)
    (u : ∀ s ∈ ss, ∀ j ∈ candidates s, ∀ k ∈ candidates s, j = k) :
    classify true ss cap = .outside := by
  have hv := separated (cap := faults ks) (ks := ks) ⟨m,Nat.le_refl _⟩ u
  apply (outside_iff ss cap).mpr
  rintro ⟨x,hx,hc⟩
  have eq := sound (ks := x) ⟨hx,Nat.le_trans hc (Nat.le_of_lt over)⟩ hv
  exact Nat.not_lt_of_ge hc (eq ▸ over)

end Industrial

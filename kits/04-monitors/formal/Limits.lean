import Guard
namespace Industrial

/-- A pointwise comparison transfers to minimized energies by using
the second problem's minimizer to test the first. -/
theorem transfer_minimum {X Y : Type*} (f : X → ℝ) (g : Y → ℝ)
    (x : X) (y : Y) {d : ℝ} (least : ∀ a, f x ≤ f a)
    (comparison : ∀ b, ∃ a, f a ≤ (1+d)*g b) : f x ≤ (1+d)*g y := by
  obtain ⟨a,h⟩ := comparison y
  exact (least a).trans h

/-- A safe rule sees an entire oracle and may inspect any subset of it.
When the second oracle itself is in the first's noise set, it must abstain. -/
theorem common_oracle {D E L : Type*} [NormedAddCommGroup E]
    {A B : D → E} {t : ℝ} (p : 0 ≤ t) (close : ∀ x, ‖A x - B x‖ ≤ t*‖A x‖)
    {a b : L} (different : a ≠ b)
    (rule : (D → E) → Option L)
    (safeA : ∀ y l, (∀ x, ‖y x - A x‖ ≤ t * ‖A x‖) → rule y = some l → l = a)
    (safeB : ∀ y l, (∀ x, ‖y x - B x‖ ≤ t * ‖B x‖) → rule y = some l → l = b) :
    (∀ x, ‖B x - A x‖ ≤ t*‖A x‖) ∧
    (∀ x, ‖B x - B x‖ ≤ t*‖B x‖) ∧ rule B = none := by
  have okA : ∀ x, ‖B x - A x‖ ≤ t*‖A x‖ := fun x => by rw [norm_sub_rev]; exact close x
  have okB : ∀ x, ‖B x - B x‖ ≤ t*‖B x‖ := fun x => by simp [mul_nonneg p (norm_nonneg _)]
  refine ⟨okA,okB,?_⟩
  cases h : rule B with
  | none => rfl
  | some l => exact (different ((safeA B l okA h).symm.trans (safeB B l okB h))).elim

/-- The first time closed intervals of centers [a,b] and [c,d] meet
under relative error r and additive errors p and q. -/
def enlarged (a b p r y : ℝ) : Prop :=
  (1-r)*a - p ≤ y ∧ y ≤ (1+r)*b + p

theorem first_touch {a b c d p q r : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∃ y, enlarged a b p r y ∧ enlarged c d q r y) ↔ c-b-p-q ≤ r*(b+c) := by
  constructor
  · rintro ⟨y,⟨_,hi⟩,lo,_⟩
    linarith only [hi,lo]
  · intro h
    have s := sub_nonneg.mpr hr1
    have t := (ha.trans hab).trans hbc
    have hb : (1-r)*a ≤ (1-r)*b := mul_le_mul_of_nonneg_left hab s
    have hc : (1-r)*c ≤ (1-r)*d := mul_le_mul_of_nonneg_left hcd s
    have br := mul_nonneg hr (ha.trans hab)
    have dr := mul_nonneg hr (t.trans hcd)
    have ad := mul_le_mul_of_nonneg_left ((hab.trans hbc).trans hcd) s
    refine ⟨max ((1-r)*a-p) ((1-r)*c-q), ⟨le_max_left _ _,max_le ?_ ?_⟩,
      le_max_right _ _,max_le ?_ ?_⟩
    · linarith only [hb, hp, br]
    · linarith only [h]
    · linarith only [ad, hp, hq, dr]
    · linarith only [hc, hq, dr]

theorem sharp_margin {a b c d p q r : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hr1 : r ≤ 1) (den : 0 < b+c) :
    (¬∃ y, enlarged a b p r y ∧ enlarged c d q r y) ↔ r < (c-b-p-q)/(b+c) := by
  rw [first_touch ha hab hbc hcd hp hq hr hr1, not_le, lt_div_iff₀ den]

end Industrial

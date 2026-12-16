import Fractional
/-! First contact for independent complex-coordinate disks. -/
namespace Wave

theorem disk_contact {p q : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ z : ℂ, ‖z-p‖ ≤ a ∧ ‖z-q‖ ≤ b) ↔ ‖p-q‖ ≤ a+b := by
  constructor
  · rintro ⟨z,h,k⟩
    rw [norm_sub_rev] at h
    exact (triangle p z q).trans (add_le_add h k)
  · intro h
    by_cases hs : a+b = 0
    · rw [hs] at h
      have hq := norm_le_zero_iff.mp h
      exact ⟨p,by simp [ha],by simp [hq,hb]⟩
    have hpos := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs)
    let u := a/(a+b)
    let v := b/(a+b)
    have hu : 0 ≤ u := div_nonneg ha hpos.le
    have hv : 0 ≤ v := div_nonneg hb hpos.le
    have s : u+v = 1 := by unfold u v; rw [←add_div,div_self hs]
    have eq : (u:ℂ) + (v:ℂ) = 1 := by rw [←Complex.ofReal_add,s,Complex.ofReal_one]
    refine ⟨p + ↑u*(q-p),?_,?_⟩
    · rw [add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg hu,norm_sub_rev]
      exact (mul_le_mul_of_nonneg_left h hu).trans (le_of_eq (div_mul_cancel₀ _ hs))
    · have h1 : p + ↑u*(q-p)-q = ↑v*(p-q) := by
        have hi : (u:ℂ) = 1-(v:ℂ) := eq_sub_of_add_eq eq
        rw [hi]; ring
      rw [h1,norm_mul,Complex.norm_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_left h hv).trans (le_of_eq (div_mul_cancel₀ _ hs))

variable {I : Type*}
def Fits (p : I → Disk) (z : I → ℂ) : Prop := ∀ i, (p i).has (z i)

theorem product_contact {p q : I → Disk}
    (hp : ∀ i, 0 ≤ (p i).radius) (hq : ∀ i, 0 ≤ (q i).radius) :
    (∃ z, Fits p z ∧ Fits q z) ↔
      ∀ i, ‖(p i).center - (q i).center‖ ≤ (p i).radius+(q i).radius := by
  constructor
  · rintro ⟨z,u,v⟩ i
    exact (disk_contact (hp i) (hq i)).mp ⟨z i, u i, v i⟩
  · intro h
    have overlap := fun i => (disk_contact (hp i) (hq i)).mpr (h i)
    exact ⟨fun i => Classical.choose (overlap i), fun i => (Classical.choose_spec (overlap i)).1,
      fun i => (Classical.choose_spec (overlap i)).2⟩

theorem separates {p q : I → Disk} {i : I}
    (gap : (p i).radius+(q i).radius < ‖(p i).center-(q i).center‖)
    {z : I → ℂ} (inside : Fits p z) : ¬ Fits q z := by
  intro both
  have h : ‖z i-(p i).center‖ ≤ (p i).radius := inside i
  rw [norm_sub_rev] at h
  exact (not_lt_of_ge ((triangle _ (z i) _).trans (add_le_add h (both i)))) gap

noncomputable def expand (p : I → Disk) (w : I → ℝ) (r : ℝ) (i : I) : Disk :=
  ⟨(p i).center,(p i).radius + r * w i⟩

noncomputable def price (p q : I → Disk) (u v : I → ℝ) (i : I) : ℝ :=
  (‖(p i).center-(q i).center‖-(p i).radius-(q i).radius)/(u i+v i)

theorem first_contact {p q : I → Disk} {u v : I → ℝ} {r : ℝ}
    (hp : ∀ i, 0 ≤ (p i).radius) (hq : ∀ i, 0 ≤ (q i).radius)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (den : ∀ i, 0 < u i + v i)
    (hr : 0 ≤ r) :
    (∃ z, Fits (expand p u r) z ∧ Fits (expand q v r) z) ↔
      ∀ i, price p q u v i ≤ r := by
  have h1 : ∀ i, 0 ≤ (expand p u r i).radius := fun i =>
    add_nonneg (hp i) (mul_nonneg hr (hu i))
  have h2 : ∀ i, 0 ≤ (expand q v r i).radius := fun i =>
    add_nonneg (hq i) (mul_nonneg hr (hv i))
  rw [product_contact h1 h2]
  apply forall_congr'
  intro i
  unfold price
  rw [div_le_iff₀ (den i)]
  dsimp only [expand]
  constructor <;> intro h <;> linarith only [h]

theorem sharp_radius {p q : I → Disk} {u v : I → ℝ} {r : ℝ}
    (hp : ∀ i, 0 ≤ (p i).radius) (hq : ∀ i, 0 ≤ (q i).radius)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (den : ∀ i, 0 < u i + v i)
    (hr : 0 ≤ r) (j : I) (largest : ∀ i, price p q u v i ≤ price p q u v j) :
    (∃ z, Fits (expand p u r) z ∧ Fits (expand q v r) z) ↔
      max 0 (price p q u v j) ≤ r := by
  rw [first_contact hp hq hu hv den hr,max_le_iff]
  exact ⟨fun h => ⟨hr,h j⟩,fun h i => (largest i).trans h.2⟩

theorem forced_abstention {L : Type*} {p q : I → Disk} {a b : L}
    (hp : ∀ i, 0 ≤ (p i).radius) (hq : ∀ i, 0 ≤ (q i).radius)
    (overlap : ∀ i, ‖(p i).center-(q i).center‖ ≤ (p i).radius+(q i).radius)
    (different : a ≠ b) (rule : (I → ℂ) → Option L)
    (safeP : ∀ z l, Fits p z → rule z = some l → l = a)
    (safeQ : ∀ z l, Fits q z → rule z = some l → l = b) :
    ∃ z, Fits p z ∧ Fits q z ∧ rule z = none := by
  obtain ⟨z,h,k⟩ := (product_contact hp hq).mpr overlap
  refine ⟨z,h,k,?_⟩
  cases eq : rule z with
  | none => rfl
  | some l => exact (different ((safeP z l h eq).symm.trans (safeQ z l k eq))).elim

end Wave

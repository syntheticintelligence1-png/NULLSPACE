import Instrument
namespace Industrial

theorem passive_load {Z : ℂ} {r M : ℝ}
    (supply : 0 < r) (passive : 0 ≤ Z.re) (bound : ‖Z‖ ≤ M) (small : M ≤ r) :
    ‖(r:ℂ) / (↑r + Z)‖ ≤ 1 ∧ r/(r+M) ≤ ((r:ℂ) / (↑r + Z)).re := by
  have nonneg := (norm_nonneg _).trans bound
  have right := add_pos_of_pos_of_nonneg supply nonneg
  have lower : r ≤ ‖(r:ℂ)+Z‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re]
    exact le_add_of_nonneg_right passive
  have den := supply.trans_le lower
  constructor
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos supply]
    exact (div_le_one den).mpr lower
  · have den2 : 0 < Complex.normSq (↑r+Z) := by
      rw [← Complex.sq_norm]
      exact pow_pos den 2
    rw [Complex.div_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,
      Complex.ofReal_re,Complex.add_re,Complex.ofReal_re]
    apply (div_le_div_iff₀ right den2).mpr
    have h1 := mul_nonneg (sub_nonneg.mpr small)
      (sub_nonneg.mpr ((Complex.re_le_norm Z).trans bound))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) bound 2
    rw [Complex.sq_norm,Complex.normSq_apply] at h2
    have h : Complex.normSq (↑r+Z) ≤ (r+Z.re)*(r+M) := by
      rw [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
      linarith only [h1,h2]
    exact (mul_le_mul_of_nonneg_left h supply.le).trans (le_of_eq (by ring))

/-- Tight, asymmetric real envelope for a complex disk and passive load. -/
theorem load_envelope {H V g : ℂ} {l u α r M : ℝ}
    (disk : ‖V - ↑((u+l)/2)‖ ≤ (u-l)/2) (hl : 0 ≤ l)
    (gain : ‖g-1‖ ≤ α) (h : ‖H‖ ≤ 1) (phase : r/(r+M) ≤ H.re) (den : 0 < r+M) :
    l - (l+u)/2*(M/(r+M)) - α*u ≤ (H*(g*V)).re ∧ (H*(g*V)).re ≤ u + α*u := by
  have nonneg : 0 ≤ (u+l)/2 := by linarith only [hl,(norm_nonneg _).trans disk]
  have a := complex_gain disk gain
  rw [abs_of_nonneg nonneg,show (u+l)/2 + (u-l)/2 = u by ring] at a
  have e : ‖H * (g * V - ↑((u+l)/2))‖ ≤ (u-l)/2 + α*u := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans a
  have re := abs_le.mp ((Complex.abs_re_le_norm _).trans e)
  rw [mul_sub,Complex.sub_re,Complex.mul_re H (↑((u+l)/2):ℂ),
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at re
  have iden : r/(r+M) = 1-M/(r+M) := by
    rw [eq_sub_iff_add_eq,←add_div,div_self den.ne']
  rw [iden] at phase
  have lo := mul_le_mul_of_nonneg_right phase nonneg
  have hi := mul_le_mul_of_nonneg_right ((Complex.re_le_norm H).trans h) nonneg
  constructor <;> linarith only [re.1,re.2,lo,hi]

theorem tick_cover {y : ℤ} {lo hi : ℝ} {b : Band}
    (lower : lo ≤ y) (upper : (y:ℝ) ≤ hi)
    (l : b.lo ≤ ⌈lo⌉) (u : ⌊hi⌋ ≤ b.hi) : b.covers y :=
  ⟨l.trans (Int.ceil_le.mpr lower), (Int.le_floor.mpr upper).trans u⟩

theorem outside_site {s : Site} {ss : List Site} {v η : ℝ} (cap : Nat)
    (included : s ∈ ss) (meter : |(s.y:ℝ)-v| ≤ η)
    (far : ∀ b ∈ s.bands, v + η < b.lo ∨ (b.hi:ℝ) < v - η) :
    classify true ss cap = .outside := by
  have empty : candidates s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨b,hb,⟨lo,hi⟩,_⟩ := (member_iff s k).mp hk
    have h1 := (Int.cast_le (R := ℝ)).mpr lo
    have h2 := (Int.cast_le (R := ℝ)).mpr hi
    rcases far b hb with hl|hr
    · linarith only [h1,(abs_le.mp meter).2,hl]
    · linarith only [h2,(abs_le.mp meter).1,hr]
  have e : emptySite ss = true := List.any_eq_true.mpr ⟨s,included,by simp [empty]⟩
  rw [outside_iff, ← possible_iff]
  simp [impossible,e]

end Industrial

import Complete

/-!
# How the guarantee changes with the lower loss threshold

A fault-specific change of loss scales every response by exactly the
same factor. The change uses only the intact edge resistance. It is
independent of the test, and thus works for an entire design at once.
-/
noncomputable section
namespace Blind
open Grid
variable {m k : ℕ}
set_option maxHeartbeats 1400000

def shrink (s d R : ℝ) := s*d/(1-(1-s)*d*R)

theorem shrink_spec {s d R : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hr : 0 ≤ R) (hr' : R ≤ 3/4) :
    s*d ≤ shrink s d R ∧ shrink s d R ≤ d ∧
    shrink s d R/(1-shrink s d R*R) = s*(d/(1-d*R)) := by
  let A := 1-(1-s)*d*R
  have hx : d*R ≤ 3/4 := by nlinarith
  have hlo : s ≤ A := by
    unfold A
    linarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1-d*R by linarith)]
  have hhi : A ≤ 1 := by
    unfold A
    exact sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') hd) hr)
  have ha : 0 < A := hs.trans_le hlo
  change s*d ≤ s*d/A ∧ s*d/A ≤ d ∧ (s*d/A)/(1-s*d/A*R) = s*(d/(1-d*R))
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ ha]
    exact mul_le_of_le_one_right (mul_nonneg hs.le hd) hhi
  · rw [div_le_iff₀ ha, mul_comm d A]
    exact mul_le_mul_of_nonneg_right hlo hd
  · rw [show 1-s*d/A*R = (1-d*R)/A by
          field_simp
          unfold A
          ring,
        div_div_div_cancel_right₀ ha.ne']
    ring

theorem exact_signal {p : Edge → Grid.Field} (hm : 0 < m) (hp : Dipoles m p)
    {e : Edge} (he : Good m e) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    {i j : Node m} {u w : Grid.Field} (hu : ∀ v, E m u v = volt i j v)
    (hw : PairSolution i j e d w) :
    volt i j w - volt i j u = d/(1-d*resistance p e)*(drop e u)^2 := by
  have h : Responds m e d u w := fun v => (hw v).trans (hu v).symm
  have hn : 1 - d * drop e (p e) ≠ 0 := by
    have hr := (all_resistances hm hp he).2
    unfold resistance at hr
    nlinarith
  rw [← hu, ← hu, grid_readout (hp _ he) hn h u, resistance, sq, mul_assoc]

theorem pair_exists {e : Edge} (hm : 0 < m) (he : Good m e) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (i j : Node m) : ∃ w, PairSolution i j e d w := by
  obtain ⟨u,hu⟩ := exists_pair i j
  obtain ⟨w,hw⟩ := grid_repair hm he hd hd' u
  exact ⟨w,fun v => (hw v).trans (hu v)⟩

/-- The choice of d₁ and d₂ is made before quantifying over i,j. -/
theorem simultaneous_scaling (hm : 0 < m)
    {s d d' : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {e f : Edge} (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hf0 : 0 ≤ d') (hf1 : d' ≤ 1) :
    ∃ d₁ d₂, s*d ≤ d₁ ∧ d₁ ≤ d ∧ s*d' ≤ d₂ ∧ d₂ ≤ d' ∧
      ∀ (i j : Node m) (w w' v v' : Grid.Field),
        PairSolution i j e d w → PairSolution i j f d' w' →
        PairSolution i j e d₁ v → PairSolution i j f d₂ v' →
        volt i j v - volt i j v' = s*(volt i j w - volt i j w') := by
  obtain ⟨p,hp⟩ := dipoles_exist hm
  obtain ⟨hr1,hr2⟩ := all_resistances hm hp he
  obtain ⟨hr3,hr4⟩ := all_resistances hm hp hf
  obtain ⟨hl,hu,hg⟩ := shrink_spec hs hs' hd hd' hr1 hr2
  obtain ⟨hl',hu',hg'⟩ := shrink_spec hs hs' hf0 hf1 hr3 hr4
  refine ⟨_,_,hl,hu,hl',hu',?_⟩
  intro i j w w' v v' hw hw' hv hv'
  obtain ⟨u,hU⟩ := exists_pair i j
  have h1 := exact_signal hm hp he hd hd' hU hw
  have h2 := exact_signal hm hp hf hf0 hf1 hU hw'
  have h3 := exact_signal hm hp he ((mul_nonneg hs.le hd).trans hl) (hu.trans hd') hU hv
  have h4 := exact_signal hm hp hf ((mul_nonneg hs.le hf0).trans hl') (hu'.trans hf1) hU hv'
  rw [hg] at h3
  rw [hg'] at h4
  linear_combination h3 - h4 - s*h1 + s*h2

def Ambiguity (i j : Fin k → Node m) (a z : ℝ) : Prop :=
  ∃ (e f : Edge) (d d' : ℝ), Good m e ∧ Good m f ∧ e ≠ f ∧
    a ≤ d ∧ d ≤ 1 ∧ a ≤ d' ∧ d' ≤ 1 ∧ PairClose i j e f d d' z

/-- Equivalent threshold form of Δ(S;sa) ≤ s Δ(S;a), for a fixed
family of ordinary pairs S. The families need not be on the rim. -/
theorem scale_ambiguity (hm : 0 < m) {i j : Fin k → Node m}
    {a z s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hs' : s ≤ 1)
    (h : Ambiguity i j a z) : Ambiguity i j (s*a) (s*z) := by
  obtain ⟨e,f,d,d',he,hf,hne,h1,h2,h3,h4,hclose⟩ := h
  obtain ⟨d₁,d₂,hl,hu,hl',hu',hscale⟩ :=
    simultaneous_scaling hm hs hs' he hf (ha.trans h1) h2 (ha.trans h3) h4
  refine ⟨e,f,d₁,d₂,he,hf,hne,(mul_le_mul_of_nonneg_left h1 hs.le).trans hl,
    hu.trans h2,(mul_le_mul_of_nonneg_left h3 hs.le).trans hl',hu'.trans h4,?_⟩
  intro l
  constructor
  · obtain ⟨v,hv⟩ := pair_exists hm he ((mul_nonneg hs.le (ha.trans h1)).trans hl)
      (hu.trans h2) (i l) (j l)
    obtain ⟨v',hv'⟩ := pair_exists hm hf ((mul_nonneg hs.le (ha.trans h3)).trans hl')
      (hu'.trans h4) (i l) (j l)
    exact ⟨v,v',hv,hv'⟩
  · intro v v' hv hv'
    obtain ⟨w,w',hw,hw'⟩ := (hclose l).1
    rw [hscale _ _ _ _ _ _ hw hw' hv hv', abs_mul, abs_of_pos hs]
    exact mul_lt_mul_of_pos_left ((hclose l).2 w w' hw hw') hs

theorem sparse_scaled (hd : 0 < radius m k) (i j : Fin k → Node m)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Ambiguity i j a (800*a/(radius m k:ℝ)^5) ∧
    (a ≤ 1/10 → Ambiguity i j a (6100*a/(radius m k:ℝ)^6)) := by
  have hm : 0 < m := by
    by_contra h
    simp [show m = 0 by omega,radius] at hd
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfull,d,d',h1,h2,h3,h4,hpart⟩ :=
    universal_pairs hd i j
  constructor
  · have hh : Ambiguity i j 1 (800/(radius m k:ℝ)^5) :=
      ⟨e,f,1,1,he,hf,hef,le_rfl,le_rfl,le_rfl,le_rfl,hfull⟩
    have hh' := scale_ambiguity hm (by norm_num) ha ha' hh
    rw [mul_one,← mul_div_assoc,mul_comm a] at hh'
    exact hh'
  · intro h
    have hh : Ambiguity i j (1/10) (610/(radius m k:ℝ)^6) :=
      ⟨e,g,d,d',he,hg,heg,h1,h2,h3,h4,hpart⟩
    have hh' := scale_ambiguity hm (s:=10*a) (by norm_num) (by positivity) (by linarith) hh
    rw [show 10*a*(1/10)=a by ring,← mul_div_assoc,show 10*a*610=6100*a by ring] at hh'
    exact hh'

#print axioms simultaneous_scaling
#print axioms scale_ambiguity
#print axioms sparse_scaled
end Blind

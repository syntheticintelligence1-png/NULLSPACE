import Center
import CenterFinish
import Mirror
import AllSizes
import Universal
import CosDiff
import Decode

/-!
# From reflected boundary voltages to an all-load power obstruction

A common orientation and a common loss are used for the two faults.
Symmetry makes their gains exactly equal. All prechosen drives, including
a family indexed by an arbitrary type, confront the same pair.
-/
noncomputable section
namespace Blind
open Grid Finset
variable {m : ℕ}
set_option maxHeartbeats 1800000

private lemma edge_sq {p : Grid.Field} {e : Edge} (he : Good m e) :
    (drop e p)^2 ≤ E m p p := by
  have nn (w : ℕ → ℝ) : 0 ≤ line m w w :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have aux (w : ℕ → ℝ) (i : ℕ) (hi : i < m) :
      (w (i+1)-w i)^2 ≤ line m w w := by
    rw [sq]
    exact single_le_sum (f:=fun k => (w (k+1)-w k) * (w (k+1)-w k))
      (fun _ _ => mul_self_nonneg _) (mem_range.mpr hi)
  rw [E]
  cases e with
  | H i j =>
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => nn _)
    exact (aux (fun x => p x j) i he.1).trans
      (single_le_sum (f:=fun y => line m (fun x => p x y) (fun x => p x y))
        (fun y _ => nn _) (mem_range.mpr (Nat.lt_succ_of_le he.2)))
  | Vt i j =>
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => nn _)
    exact (aux (p i) j he.2).trans
      (single_le_sum (f:=fun x => line m (p x) (p x))
        (fun x _ => nn _) (mem_range.mpr (Nat.lt_succ_of_le he.1)))

private lemma walk (w : ℕ → ℝ) {j : ℕ} (hj : j ≤ m)
    (h : ∀ i < m, |w (i+1) - w i| ≤ 1) : |w j - w 0| ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show w (j+1) - w 0 = (w (j+1)-w j)+(w j-w 0) by ring]
    apply (abs_add_le _ _).trans
    push_cast
    linarith only [h j hj, ih (by omega)]

lemma dipole_diameter (hm : 0 < m) {e : Edge} (he : Good m e) {p : Grid.Field}
    (hp : ∀ v, E m p v = drop e v) (i : Node m) :
    |sample m p i - p 0 0| ≤ 2*(m:ℝ) := by
  obtain ⟨z,hz,_,hr,_⟩ := grid_dipole hm he (d:=1) (by norm_num) le_rfl
  have h (a : Edge) (ha : Good m a) : |drop a p| ≤ 1 := by
    have h0 := edge_sq (p:=p) ha
    rw [hp, ← hz p, symmE, hp] at h0
    rw [abs_le]
    constructor <;> nlinarith only [h0,hr]
  rw [show sample m p i - p 0 0 =
    (p i.1 i.2 - p 0 i.2) + (p 0 i.2 - p 0 0) by unfold sample; ring]
  apply (abs_add_le _ _).trans
  have hx : i.1.val ≤ m := Nat.le_of_lt_succ i.1.isLt
  have hy : i.2.val ≤ m := Nat.le_of_lt_succ i.2.isLt
  exact (add_le_add
    (walk (fun x => p x i.2) hx (fun j hj => h (.H j i.2.val) ⟨hj,hy⟩))
    (walk (p 0) hy (fun j hj => h (.Vt 0 j) ⟨by omega,hj⟩))).trans
    (by exact_mod_cast (by omega))

lemma crude_load (hm : 0 < m) {e : Edge} (he : Good m e) {p : Grid.Field}
    (hp : ∀ v, E m p v = drop e v) (b : Node m → ℝ) (hb : ∑ i, |b i| ≤ 2)
    (u : Grid.Field) (hu : ∀ v, E m u v = ∑ s, b s * sample m v s) :
    |drop e u| ≤ 4*(m:ℝ) := by
  have hz : (∑ i, b i * p 0 0) = 0 := by
    simpa [E, line, sample] using (hu (fun _ _ => p 0 0)).symm
  have h := load_bound b (fun i => sample m p i - p 0 0) hb
    (show 0 ≤ 2*(m:ℝ) by positivity) (dipole_diameter hm he hp)
  simp only [mul_sub, sum_sub_distrib, hz, sub_zero] at h
  rw [← hp, symmE, hu]
  linarith

def centerX (m : ℕ) := (m-1)/2
def centerU (m : ℕ) := vertical m (centerX m) (centerX m) (dc m) (ratio m)
def centerV (m : ℕ) := vertical m (m-centerX m) (centerX m) (dc m) (ratio m)

def CenterLoad (m : ℕ) :=
  ∀ b : Node m → ℝ, (∑ s, |b s| ≤ 2) → (∀ s, b s ≠ 0 → Rim m s.1.val s.2.val) →
  ∀ g : ℝ, |g| ≤ 4 →
  |g*(∑ s, b s * sample m (centerU m) s)^2 - g*(∑ s, b s * sample m (centerV m) s)^2|
    < 200000000 / ((m:ℝ)+1)^3

theorem center_reduction_scaled {L : Type*} (hm : 0 < m) (hc : 3 ≤ m → CenterLoad m)
    (b : L → Node m → ℝ) (u : L → Grid.Field)
    (hu : ∀ j v, E m (u j) v = ∑ s, b j s * sample m v s)
    (hb : ∀ j, ∑ s, |b j s| ≤ 2)
    (hs : ∀ j s, b j s ≠ 0 → Rim m s.1.val s.2.val) :
    ∃ e f : Edge, Good m e ∧ Good m f ∧ e ≠ f ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ a : ℝ, 0 < a → d ≤ a →
        IndistinguishableBelow m u e f d d (a * (200000000/((m:ℝ)+1)^3)) := by
  let x := centerX m
  let e := Edge.Vt x x
  let f := Edge.Vt (m-x) x
  have hx : x < m := by unfold x centerX; omega
  have he : Good m e := ⟨hx.le,hx⟩
  have hf : Good m f := ⟨by omega,hx⟩
  have hne : e ≠ f := by unfold e f x centerX; simp; omega
  have hU (v) : E m (centerU m) v = drop e v := dipole_eq hm (bands m) hx.le hx v
  have hV (v) : E m (centerV m) v = drop f v :=
    dipole_eq hm (bands m) (Nat.sub_le _ _) hx v
  obtain ⟨p,hp⟩ := dipoles_exist hm
  have hres : resistance p f = resistance p e := by
    rw [resistance,resistance,← hV, symmE, hp _ hf, ← hU (p e), symmE _ (centerU m), hp _ he]
    exact (mirror_resistance hm (bands m) hx.le hx).1
  refine ⟨e,f,he,hf,hne,?_⟩
  intro d hd hd' a ha hda
  let g := (d/a) / (1 - d * resistance p e)
  have hfrac : d/a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
  have hg : |g| ≤ 4 := by
    have hhi := (all_resistances hm hp he).2
    have hn : 1/4 ≤ 1 - d * resistance p e := by nlinarith
    have hn' : 0 < 1 - d * resistance p e := by linarith
    rw [abs_of_nonneg (show 0 ≤ g by unfold g; positivity)]
    exact (div_le_iff₀ hn').mpr (by linarith)
  apply close_powers hm hp he hf hd hd' hd hd'
  intro j
  have heq : d / (1 - d * resistance p e) = a*g := by
    unfold g
    rw [← mul_div_assoc, mul_div_cancel₀ _ ha.ne']
  rw [power, power, hres, heq, mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_pos ha]
  apply mul_lt_mul_of_pos_left _ ha
  change |g * (drop e (u j))^2 - g * (drop f (u j))^2| < _
  by_cases hm3 : 3 ≤ m
  · rw [← hU, ← hV, symmE m (centerU m), symmE m (centerV m), hu, hu]
    exact hc hm3 (b j) (hb j) (hs j) g hg
  · have hm2 : (m:ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
    have aux (a : ℝ) (h : |a| ≤ 4*(m:ℝ)) : |g*a^2| ≤ 256 := by
      rw [abs_mul,abs_sq]
      have h' := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |a| ≤ 8) 2
      rw [sq_abs] at h'
      exact (mul_le_mul hg h' (sq_nonneg _) (by norm_num)).trans (by norm_num)
    apply lt_of_le_of_lt (abs_sub _ _)
    apply lt_of_le_of_lt (add_le_add
      (aux _ (crude_load hm he hU _ (hb j) (u j) (hu j)))
      (aux _ (crude_load hm hf hV _ (hb j) (u j) (hu j))))
    rw [lt_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)
      (show (m:ℝ)+1 ≤ 3 by linarith) 3]

theorem center_physical_scaled {L : Type*} (hm : 0 < m)
    (b : L → Node m → ℝ) (u : L → Grid.Field)
    (hu : ∀ j v, E m (u j) v = ∑ s, b j s * sample m v s)
    (hb : ∀ j, ∑ s, |b j s| ≤ 2)
    (hs : ∀ j s, b j s ≠ 0 → Rim m s.1.val s.2.val) :
    ∃ e f : Edge, Good m e ∧ Good m f ∧ e ≠ f ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ a : ℝ, 0 < a → d ≤ a →
        IndistinguishableBelow m u e f d d (a * (200000000/((m:ℝ)+1)^3)) := by
  apply center_reduction_scaled hm _ b u hu hb hs
  intro h3
  obtain ⟨h1,h2,h3',h4,h5,h6⟩ := center_estimates h3 (bands m)
    (fun _ hx _ hy _ hi _ hj => cross hm (bands m) hx hy hi hj) (dc_diff m)
  intro a ha ht g hg
  exact center_load h3 h1 h2 h3' h4 h5 h6 a ha ht hg

/-- A single pair of faults shadows one another simultaneously for
every rim pair, and for every common loss including complete deletion. -/
theorem center_all_pairs_scaled (hm : 0 < m) :
    ∃ e f : Edge, Good m e ∧ Good m f ∧ e ≠ f ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ a : ℝ, 0 < a → d ≤ a → ∀ s t : Node m,
      Rim m s.1.val s.2.val → Rim m t.1.val t.2.val →
      (∃ w w', PairSolution s t e d w ∧ PairSolution s t f d w') ∧
      (∀ w w', PairSolution s t e d w → PairSolution s t f d w' →
       |volt s t w - volt s t w'| < a * (200000000/((m:ℝ)+1)^3)) := by
  let P := {s : Node m // Rim m s.1.val s.2.val}
  let b (j : P × P) := MeshEnergy.dipole j.1.val j.2.val
  let u (j : P × P) := (exists_pair j.1.val j.2.val).choose
  have hu (j : P × P) (v : Grid.Field) : E m (u j) v = volt j.1.val j.2.val v :=
    (exists_pair j.1.val j.2.val).choose_spec v
  have hu' (j : P × P) (v : Grid.Field) : E m (u j) v = ∑ s, b j s * sample m v s := by
    rw [hu, ← MeshEnergy.work, show b j = MeshEnergy.dipole j.1.val j.2.val by rfl,
      MeshEnergy.dipole_work]
    rfl
  have hs (j : P × P) (s : Node m) (h : b j s ≠ 0) : Rim m s.1.val s.2.val := by
    by_cases h1 : j.1.val = s
    · subst s; exact j.1.property
    by_cases h2 : j.2.val = s
    · subst s; exact j.2.property
    simp [b,MeshEnergy.dipole,h1,h2] at h
  obtain ⟨e,f,he,hf,hne,h⟩ := center_physical_scaled hm b u hu' (fun _ => dipole_bound _ _) hs
  refine ⟨e,f,he,hf,hne,?_⟩
  intro d hd hd' a ha hda s t hs ht
  let j : P × P := (⟨s,hs⟩,⟨t,ht⟩)
  have hu0 (v) : E m (u j) v = volt s t v := hu j v
  have eq (a : Edge) (w : Grid.Field) : PairSolution s t a d w ↔ Responds m a d (u j) w := by
    simp only [PairSolution, Responds, hu0]
  simp only [eq, ← hu0]
  exact h d hd hd' a ha hda j

theorem center_physical {L : Type*} (hm : 0 < m)
    (b : L → Node m → ℝ) (u : L → Grid.Field)
    (hu : ∀ j v, E m (u j) v = ∑ s, b j s * sample m v s)
    (hb : ∀ j, ∑ s, |b j s| ≤ 2)
    (hs : ∀ j s, b j s ≠ 0 → Rim m s.1.val s.2.val) :
    ∃ e f : Edge, Good m e ∧ Good m f ∧ e ≠ f ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        IndistinguishableBelow m u e f d d (200000000/((m:ℝ)+1)^3) := by
  obtain ⟨e,f,he,hf,hne,h⟩ := center_physical_scaled hm b u hu hb hs
  refine ⟨e,f,he,hf,hne,?_⟩
  intro d hd hd'
  simpa only [one_mul] using h d hd hd' 1 (by norm_num) hd'

/-- A single pair of faults shadows one another simultaneously for
every rim pair, and for every common loss including complete deletion. -/
theorem center_all_pairs (hm : 0 < m) :
    ∃ e f : Edge, Good m e ∧ Good m f ∧ e ≠ f ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ s t : Node m,
      Rim m s.1.val s.2.val → Rim m t.1.val t.2.val →
      (∃ w w', PairSolution s t e d w ∧ PairSolution s t f d w') ∧
      (∀ w w', PairSolution s t e d w → PairSolution s t f d w' →
       |volt s t w - volt s t w'| < 200000000/((m:ℝ)+1)^3) := by
  obtain ⟨e,f,he,hf,hne,h⟩ := center_all_pairs_scaled hm 
  refine ⟨e,f,he,hf,hne,?_⟩
  intro d hd hd'
  simpa only [one_mul] using h d hd hd' 1 (by norm_num) hd'

#print axioms center_physical
#print axioms center_all_pairs
end Blind

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# A single conductance loss on an arbitrary finite unit network

The types of vertices and oriented edge labels can be arbitrary finite types.
Each physical edge occurs exactly once. Only its orientation is arbitrary.
No choice of ground is required. The source may be distributed.

All results use real numbers. The change formula follows directly from
Kirchhoff's equations, including existence of solutions. A square detour
suffices for the quantitative bound, without graph-wide connectivity.
-/

noncomputable section
namespace MeshEnergy
variable {V E : Type*}

/-- Orientation fixes the sign of the voltage drop. -/
structure Network (V E : Type*) where
  src : E → V
  dst : E → V

def drop (G : Network V E) (e : E) (u : V → ℝ) := u (G.src e) - u (G.dst e)

def dipole [DecidableEq V] (s t : V) (i : V) : ℝ :=
  (if s = i then 1 else 0) - (if t = i then 1 else 0)

variable [Fintype V] [Fintype E] (G : Network V E)

/-- Boundary work or power, depending on the current and voltage used. -/
def work (b u : V → ℝ) : ℝ := ∑ i, b i * u i

theorem dipole_work [DecidableEq V] (s t : V) (u : V → ℝ) :
    work (dipole s t) u = u s - u t := by
  simp [work, dipole, sub_mul, ite_mul, Finset.sum_sub_distrib]

def energy (u v : V → ℝ) := ∑ e, drop G e u * drop G e v

omit [Fintype V] in
theorem symm_energy (u v : V → ℝ) : energy G u v = energy G v u := by
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  exact mul_comm _ _

/-- The intact and damaged Kirchhoff equations tested against arbitrary
vertex potentials. Testing against a point mass recovers nodal balance. -/
def Intact (b u : V → ℝ) : Prop := ∀ v, energy G u v = work b v

def Fault (e : E) (d : ℝ) (b u : V → ℝ) : Prop :=
  ∀ v, energy G u v - d * drop G e u * drop G e v = work b v

/-- Compatibility is exactly current balance on each connected component. -/
def Compatible (b : V → ℝ) : Prop := ∀ w, (∀ e, drop G e w = 0) → work b w = 0

theorem zero_work_self {w : V → ℝ} (h : work w w = 0) : w = 0 := by
  funext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j))).mp h i
      (Finset.mem_univ _))

theorem work_sub (u v w : V → ℝ) : work (u - v) w = work u w - work v w := by
  simp [work, sub_mul, Finset.sum_sub_distrib]

section Existence
variable [DecidableEq V]

/-- Explicit intact nodal Laplacian. -/
def lap : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u i := ∑ e, drop G e u * dipole (G.src e) (G.dst e) i
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [drop, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' a u := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [drop, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem green (u v : V → ℝ) : work (lap G u) v = energy G u v := by
  change (∑ i, (∑ e, drop G e u * dipole (G.src e) (G.dst e) i) * v i) = _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  exact congrArg (drop G e u * ·) (dipole_work (G.src e) (G.dst e) v)

theorem flat_of_zero {w : V → ℝ} (hw : lap G w = 0) :
    ∀ e, drop G e w = 0 := by
  have h : energy G w w = 0 := by
    rw [← green, hw]
    simp [work]
  intro e
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (drop G a w))).mp
      h e (Finset.mem_univ _))

theorem lap_orthogonal (u w : V → ℝ) (hw : lap G w = 0) :
    work (lap G u) w = 0 := by
  rw [green]
  simp [energy, flat_of_zero G hw]

/-- Finite-dimensional solvability: the Laplacian is injective, hence
surjective, on its own range. The residual in its kernel vanishes. -/
theorem exists_nodal {b : V → ℝ} (hb : Compatible G b) :
    ∃ u, lap G u = b := by
  let L := lap G
  let A := L.rangeRestrict.domRestrict (LinearMap.range L)
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w h
    have hw : L w.val = 0 := congrArg Subtype.val h
    obtain ⟨u,hu⟩ := LinearMap.mem_range.mp w.property
    have hz := lap_orthogonal G u w.val hw
    change work (L u) _ = 0 at hz
    rw [hu] at hz
    exact Subtype.ext (zero_work_self hz)
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hA (L.rangeRestrict b)
  have hw' : L w.val = L b := congrArg Subtype.val hw
  have hz : lap G (b - w.val) = 0 := by
    change L _ = 0
    rw [map_sub, hw', sub_self]
  obtain ⟨u,hu⟩ := LinearMap.mem_range.mp w.property
  have ho := lap_orthogonal G u (b - w.val) hz
  change work (L u) _ = 0 at ho
  rw [hu] at ho
  have h : work (b - w.val) (b - w.val) = 0 := by
    rw [work_sub, hb _ (flat_of_zero G hz), ho, sub_self]
  exact ⟨u, hu.trans (sub_eq_zero.mp (zero_work_self h)).symm⟩

end Existence

theorem exists_intact {b : V → ℝ} (hb : Compatible G b) : ∃ u, Intact G b u := by
  classical
  obtain ⟨u,hu⟩ := exists_nodal G hb
  exact ⟨u, fun v => (green G u v).symm.trans (by rw [hu])⟩

/-- The intact dipole response for the edge in question. -/
def UnitEdge (e : E) (z : V → ℝ) : Prop := ∀ v, energy G z v = drop G e v

theorem exists_edge (e : E) : ∃ z, UnitEdge G e z := by
  classical
  have hb : Compatible G (dipole (G.src e) (G.dst e)) := by
    intro w hw
    rw [dipole_work]
    exact hw e
  obtain ⟨z,hz⟩ := exists_intact G hb
  exact ⟨z, fun v => (hz v).trans (dipole_work _ _ _)⟩

omit [Fintype V] in
theorem unique_resistance {e : E} {z w : V → ℝ} (hz : UnitEdge G e z)
    (hw : UnitEdge G e w) : drop G e z = drop G e w := by
  rw [← hw z, symm_energy, hz]

omit [Fintype V] in
theorem resistance_nonneg {e : E} {z : V → ℝ} (hz : UnitEdge G e z) :
    0 ≤ drop G e z := by
  rw [← hz z]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

def Links (a : E) (x y : V) :=
  (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x)

/-- A concrete alternate path of three edges. The orientation of each is free. -/
def Detour (e : E) : Prop :=
  ∃ (a b c : E) (x y : V), e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Links G a (G.src e) x ∧ Links G b x y ∧ Links G c y (G.dst e)

omit [Fintype V] [Fintype E] in
theorem link_sq {a : E} {x y : V} (h : Links G a x y) (u : V → ℝ) :
    drop G a u * drop G a u = (u x - u y)^2 := by
  rcases h with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rw [drop, hs, ht] <;> ring

omit [Fintype V] in
theorem detour_bound {e : E} (h : Detour G e) (z : V → ℝ) :
    4 * (drop G e z)^2 ≤ 3 * energy G z z := by
  classical
  obtain ⟨a,b,c,x,y,hea,heb,hec,hab,hac,hbc,ha,hb,hc⟩ := h
  have hsub : (∑ i ∈ ({e,a,b,c} : Finset E), drop G i z * drop G i z)
      ≤ energy G z z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_self_nonneg _)
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, hea, heb, hec, hab, hac, hbc, or_self, not_false_eq_true,
    link_sq G ha z, link_sq G hb z, link_sq G hc z] at hsub
  have cs (p q r : ℝ) : (p + q + r)^2 ≤ 3 * (p^2 + q^2 + r^2) := by
    nlinarith only [sq_nonneg (p-q), sq_nonneg (q-r), sq_nonneg (p-r)]
  have ht := cs (z (G.src e) - z x) (z x - z y) (z y - z (G.dst e))
  unfold drop at *
  nlinarith only [hsub,ht]

omit [Fintype V] in
theorem resistance_le {e : E} (h : Detour G e) {z : V → ℝ} (hz : UnitEdge G e z) :
    drop G e z ≤ 3 / 4 := by
  have ht := detour_bound G h z
  rw [hz] at ht
  nlinarith

omit [Fintype V] in
theorem denominator {e : E} (h : Detour G e) {z : V → ℝ} (hz : UnitEdge G e z)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    1 / 4 ≤ 1 - d * drop G e z ∧ 1 - d * drop G e z ≤ 1 := by
  constructor
  · nlinarith [resistance_le G h hz]
  · nlinarith [resistance_nonneg G hz]

def gain (e : E) (d : ℝ) (z : V → ℝ) := d / (1 - d * drop G e z)

omit [Fintype V] in
theorem gain_bounds {e : E} (h : Detour G e) {z : V → ℝ} (hz : UnitEdge G e z)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d ≤ gain G e d z ∧ gain G e d z ≤ 4 * d := by
  obtain ⟨hlo,hhi⟩ := denominator G h hz hd hd'
  have hp : 0 < 1 - d * drop G e z := by linarith
  unfold gain
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith

/-- A constructive damaged-state formula, valid whenever the denominator
is nonzero. In particular, a three-edge detour permits complete deletion. -/
theorem repair {e : E} {b u z : V → ℝ} {d : ℝ}
    (hu : Intact G b u) (hz : UnitEdge G e z)
    (hne : 1 - d * drop G e z ≠ 0) :
    Fault G e d b (u + (gain G e d z * drop G e u) • z) := by
  let k := gain G e d z * drop G e u
  have hd (i : E) : drop G i (u + k • z) = drop G i u + k * drop G i z := by
    simp only [drop, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro v
  have he : energy G (u + k • z) v = energy G u v + k * energy G z v := by
    simp only [energy, hd, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  change energy G (u + k • z) v - d * drop G e (u + k • z) * drop G e v = _
  rw [he, hd, hu, hz]
  unfold k gain
  field_simp
  ring

/-- The paired work change for an arbitrary damaged solution. Neither the
probe nor the readout has to be a single terminal pair. -/
theorem transfer {b c u v w z : V → ℝ} {e : E} {d : ℝ}
    (hu : Intact G b u) (hv : Intact G c v) (hw : Fault G e d b w)
    (hz : UnitEdge G e z) (hne : 1 - d * drop G e z ≠ 0) :
    work c w - work c u = gain G e d z * drop G e u * drop G e v := by
  have aux (q : V → ℝ) :
      energy G q w - energy G q u = d * drop G e w * drop G e q := by
    rw [symm_energy G q w, symm_energy G q u, hu]
    linarith only [hw q]
  have hs := aux z
  rw [hz, hz] at hs
  have hw' : drop G e w = drop G e u / (1 - d * drop G e z) := by
    rw [eq_div_iff hne]
    linear_combination hs
  have h := aux v
  rw [hv, hv, hw'] at h
  rw [h, gain]
  ring

/-- Ordinary resistance is the special case where both tests are the
same unit-current dipole. The right side is independent of the gauge. -/
theorem pair_change [DecidableEq V] {s t : V} {u w z : V → ℝ} {e : E} {d : ℝ}
    (hu : Intact G (dipole s t) u) (hw : Fault G e d (dipole s t) w)
    (hz : UnitEdge G e z) (hne : 1 - d * drop G e z ≠ 0) :
    (w s - w t) - (u s - u t) = gain G e d z * (drop G e u)^2 := by
  rw [← dipole_work, ← dipole_work, transfer G hu hu hw hz hne]
  ring

/-- No existence premises: every pair of compatible current patterns has
intact states, and the first has a state after the loss. Every choice of
the states gives the asserted transfer change and quantitative gain. -/
theorem single_loss {b c : V → ℝ} (hb : Compatible G b) (hc : Compatible G c)
    {e : E} (h : Detour G e) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (∃ u v w z, Intact G b u ∧ Intact G c v ∧ Fault G e d b w ∧ UnitEdge G e z) ∧
    (∀ u v w z, Intact G b u → Intact G c v → Fault G e d b w → UnitEdge G e z →
      d ≤ gain G e d z ∧ gain G e d z ≤ 4 * d ∧
      work c w - work c u = gain G e d z * drop G e u * drop G e v) := by
  have hn (z) (hz : UnitEdge G e z) : 1 - d * drop G e z ≠ 0 := by
    linarith only [(denominator G h hz hd hd').1]
  constructor
  · obtain ⟨u,hu⟩ := exists_intact G hb
    obtain ⟨v,hv⟩ := exists_intact G hc
    obtain ⟨z,hz⟩ := exists_edge G e
    exact ⟨u,v,_,z,hu,hv,repair G hu hz (hn z hz),hz⟩
  · intro u v w z hu hv hw hz
    obtain ⟨hl, hr⟩ := gain_bounds G h hz hd hd'
    exact ⟨hl,hr, transfer G hu hv hw hz (hn z hz)⟩

#print axioms exists_nodal
#print axioms unique_resistance
#print axioms detour_bound
#print axioms transfer
#print axioms pair_change
#print axioms single_loss

end MeshEnergy

import Energy
import Grid

/-!
# From the finite network to square-grid fields

This file identifies the actual finite-network energy with the sums over
natural-number coordinates in Grid. It constructs a detour for every edge,
proves existence, and derives the coded and ordinary pair responses.
-/
noncomputable section
namespace Grid
open MeshEnergy
open Edge
variable {m : ℕ}

abbrev Node (m : ℕ) := Fin (m + 1) × Fin (m + 1)
abbrev Wire (m : ℕ) := (Fin (m + 1) × Fin m) ⊕ (Fin (m + 1) × Fin m)

def mesh (m : ℕ) : Network (Node m) (Wire m) where
  src
    | .inl (j,i) => (i.succ, j)
    | .inr (i,j) => (i, j.succ)
  dst
    | .inl (j,i) => (i.castSucc, j)
    | .inr (i,j) => (i, j.castSucc)

def edgeOf : Wire m → Edge
    | .inl (j,i) => H i.val j.val
    | .inr (i,j) => Vt i.val j.val

theorem good_wire {e : Edge} (he : Good m e) : ∃ a : Wire m, edgeOf a = e := by
  cases e with
  | H i j => exact ⟨.inl (⟨j,Nat.lt_succ_of_le he.2⟩,⟨i,he.1⟩),rfl⟩
  | Vt i j => exact ⟨.inr (⟨i,Nat.lt_succ_of_le he.1⟩,⟨j,he.2⟩),rfl⟩

def sample (m : ℕ) (u : Field) (i : Node m) := u i.1 i.2

def extend (u : Node m → ℝ) : Field := fun x y =>
  if hx : x < m + 1 then
    if hy : y < m + 1 then u (⟨x,hx⟩, ⟨y,hy⟩) else 0
  else 0

@[simp] theorem sample_extend (u : Node m → ℝ) : sample m (extend u) = u := by
  funext i
  simp [sample, extend, i.1.isLt, i.2.isLt]

theorem drop_sample (a : Wire m) (u : Field) :
    MeshEnergy.drop (mesh m) a (sample m u) = drop (edgeOf a) u := by
  cases a <;> rfl

theorem energy_sample (m : ℕ) (u v : Field) :
    energy (mesh m) (sample m u) (sample m v) = E m u v := by
  simp only [E, line, Finset.sum_range, energy, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  rfl

private theorem near_side (j : Fin (m+1)) (hm : 0 < m) :
    ∃ k : Fin m, j = k.castSucc ∨ j = k.succ := by
  by_cases h : j.val < m
  · exact ⟨⟨j.val,h⟩,Or.inl rfl⟩
  · refine ⟨⟨m-1,by omega⟩,Or.inr ?_⟩
    apply Fin.ext
    simp
    omega

/-- Each physical edge has the other three sides of an adjacent square. -/
theorem mesh_detour (hm : 0 < m) (a : Wire m) : Detour (mesh m) a := by
  rcases a with ⟨j,i⟩ | ⟨i,j⟩
  · obtain ⟨k,h|h⟩ := near_side j hm <;> subst j
    · refine ⟨.inr (i.succ,k),.inl (k.succ,i),.inr (i.castSucc,k),
        (i.succ,k.succ), (i.castSucc,k.succ), ?_⟩
      simp [Links,mesh,Fin.ext_iff]
    · refine ⟨.inr (i.succ,k),.inl (k.castSucc,i),.inr (i.castSucc,k),
        (i.succ,k.castSucc), (i.castSucc,k.castSucc), ?_⟩
      simp [Links,mesh,Fin.ext_iff]
  · obtain ⟨k,h|h⟩ := near_side i hm <;> subst i
    · refine ⟨.inl (j.succ,k),.inr (k.succ,j),.inl (j.castSucc,k),
        (k.succ,j.succ), (k.succ,j.castSucc), ?_⟩
      simp [Links,mesh,Fin.ext_iff]
    · refine ⟨.inl (j.succ,k),.inr (k.castSucc,j),.inl (j.castSucc,k),
        (k.castSucc,j.succ), (k.castSucc,j.castSucc), ?_⟩
      simp [Links,mesh,Fin.ext_iff]

theorem flat_grid (u : Node m → ℝ) (hu : ∀ a, MeshEnergy.drop (mesh m) a u = 0)
    (s : Node m) : u s = u (0,0) := by
  rcases s with ⟨i,j⟩
  have hv (k : Fin (m+1)) : u (0,k) = u (0,0) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (sub_eq_zero.mp (hu (.inr (0,k)))).trans ih
  induction i using Fin.induction with
  | zero => exact hv j
  | succ i ih => exact (sub_eq_zero.mp (hu (.inl (j,i)))).trans ih

def volt (s t : Node m) (u : Field) := sample m u s - sample m u t

/-- Any two grid vertices have a unit-current solution. -/
theorem exists_pair (s t : Node m) : ∃ u : Field, ∀ v, E m u v = volt s t v := by
  have hc : Compatible (mesh m) (dipole s t) := by
    intro w hw
    rw [dipole_work, flat_grid w hw s, flat_grid w hw t, sub_self]
  obtain ⟨u,hu⟩ := exists_intact (mesh m) hc
  refine ⟨extend u, ?_⟩
  intro v
  rw [← energy_sample, sample_extend, hu, dipole_work]
  rfl

def Responds (m : ℕ) (e : Edge) (d : ℝ) (u w : Field) :=
  ∀ v, E m w v - d * drop e w * drop e v = E m u v

/-- The intact dipole response always exists, with quantitative bounds on
both the response and the gain of a partial or complete fault. -/
theorem grid_dipole (hm : 0 < m) {e : Edge} (he : Good m e)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ p : Field, (∀ v, E m p v = drop e v) ∧
      0 ≤ drop e p ∧ drop e p ≤ 3/4 ∧ 1/4 ≤ 1 - d * drop e p ∧
      d ≤ d / (1 - d * drop e p) ∧ d / (1 - d * drop e p) ≤ 4 * d := by
  obtain ⟨a,rfl⟩ := good_wire he
  obtain ⟨z,hz⟩ := exists_edge (mesh m) a
  have h := mesh_detour hm a
  refine ⟨extend z, ?_, ?_⟩
  · intro v
    rw [← energy_sample, sample_extend, hz, drop_sample]
  · rw [← drop_sample, sample_extend]
    exact ⟨resistance_nonneg _ hz, resistance_le _ h hz, (denominator _ h hz hd hd').1,
      gain_bounds _ h hz hd hd'⟩

/-- Every intact state has a solution after the fault. -/
theorem grid_repair (hm : 0 < m) {e : Edge} (he : Good m e)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (u : Field) :
    ∃ w, Responds m e d u w := by
  obtain ⟨a,rfl⟩ := good_wire he
  obtain ⟨z,hz⟩ := exists_edge (mesh m) a
  let b := lap (mesh m) (sample m u)
  have hu : Intact (mesh m) b (sample m u) := fun v => (green _ _ _).symm
  have hn : 1 - d * MeshEnergy.drop (mesh m) a z ≠ 0 := by
    linarith only [(denominator _ (mesh_detour hm a) hz hd hd').1]
  have hw := repair _ hu hz hn
  refine ⟨extend (sample m u + (gain (mesh m) a d z *
    MeshEnergy.drop (mesh m) a (sample m u)) • z), ?_⟩
  intro v
  rw [← energy_sample, ← drop_sample, ← drop_sample, sample_extend, hw,
    ← hu, energy_sample]

/-- Transfer identity for every solution, without a voltage reference. -/
theorem grid_readout {e : Edge} {p u w : Field} {d : ℝ}
    (hp : ∀ v, E m p v = drop e v) (hne : 1 - d * drop e p ≠ 0)
    (hw : Responds m e d u w) (v : Field) :
    E m v w - E m v u = d / (1 - d * drop e p) * drop e u * drop e v := by
  have h := hw p
  rw [symmE m w p, symmE m u p, hp, hp] at h
  have hx : drop e w = drop e u / (1 - d * drop e p) := by
    rw [eq_div_iff hne]
    linear_combination h
  rw [symmE m v w, symmE m v u]
  have hy := hw v
  rw [hx] at hy
  linear_combination (norm := ring) hy

theorem grid_transfer (hm : 0 < m) {e : Edge} (he : Good m e)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ p : Field, (∀ v, E m p v = drop e v) ∧
      d ≤ d / (1 - d * drop e p) ∧ d / (1 - d * drop e p) ≤ 4 * d ∧
      (∀ u : Field, ∃ w : Field, (∀ v, E m w v - d * drop e w * drop e v = E m u v) ∧
      (∀ v, E m v w - E m v u = d / (1 - d * drop e p) * drop e u * drop e v)) := by
  obtain ⟨p,hp,_,_,hlo,hl,hr⟩ := grid_dipole hm he hd hd'
  refine ⟨p,hp,hl,hr,?_⟩
  intro u
  obtain ⟨w,hw⟩ := grid_repair hm he hd hd' u
  exact ⟨w,hw,grid_readout hp (by linarith) hw⟩

/-- The same dipole solution p works simultaneously for all terminal pairs.
The formula uses its terminal difference, not a separate field per fault
and probe. -/
theorem grid_pairs (hm : 0 < m) {e : Edge} (he : Good m e)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ p : Field, (∀ v, E m p v = drop e v) ∧
      d ≤ d / (1 - d * drop e p) ∧ d / (1 - d * drop e p) ≤ 4 * d ∧
      ∀ s t : Node m,
       (∃ u w : Field, (∀ v, E m u v = volt s t v) ∧
          (∀ v, E m w v - d * drop e w * drop e v = volt s t v)) ∧
       (∀ u w : Field, (∀ v, E m u v = volt s t v) →
          (∀ v, E m w v - d * drop e w * drop e v = volt s t v) →
          volt s t w - volt s t u = d / (1 - d * drop e p) * (volt s t p)^2) := by
  obtain ⟨p,hp,_,_,hlo,hl,hr⟩ := grid_dipole hm he hd hd'
  refine ⟨p,hp,hl,hr,?_⟩
  intro s t
  constructor
  · obtain ⟨u,hu⟩ := exists_pair s t
    obtain ⟨w,hw⟩ := grid_repair hm he hd hd' u
    exact ⟨u,w,hu,fun v => (hw v).trans (hu v)⟩
  · intro u w hu hw
    have h : Responds m e d u w := fun v => (hw v).trans (hu v).symm
    have hrp : drop e u = volt s t p := by rw [← hp, symmE, hu]
    rw [← hu, ← hu, grid_readout hp (by linarith) h, hrp]
    ring

/-- The coded readings are power and two weighted boundary voltage sums.
This holds for every solution to the same drive after the loss. -/
theorem grid_code (hm : 0 < m) {e : Edge} (he : Good m e)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ (p : Field) (g : ℝ), (∀ v, E m p v = drop e v) ∧
      g = d / (1 - d * drop e p) ∧ d ≤ g ∧ g ≤ 4 * d ∧
      (∃ w, Responds m e d U w) ∧
      ∀ w, Responds m e d U w →
        E m U w - E m U U = g ∧
        E m V w - E m V U = g * A e ∧
        E m W w - E m W U = g * B e := by
  obtain ⟨p,hp,_,_,hlo,hl,hr⟩ := grid_dipole hm he hd hd'
  refine ⟨p,_,hp,rfl,hl,hr,grid_repair hm he hd hd' U,?_⟩
  intro w hw
  have h := grid_readout hp (by linarith) hw
  simp only [h, dU, mul_one, dV, dW, and_self]

#print axioms mesh_detour
#print axioms grid_transfer
#print axioms grid_readout
#print axioms grid_pairs
#print axioms grid_code

end Grid

import Green
import Expansion
import Detours

/-!
# Assembling the sparse theorem from the discrete cosine transform

The spectral parameters are indexed by i = 0,...,m-1, with cosine
frequency i+1 and side length m+1. No estimate specific to an unknown
damaged potential is assumed.
-/
noncomputable section
namespace Blind
open Finset
set_option maxHeartbeats 1600000

structure Bands (m : ℕ) (C : ℕ → ℕ → ℝ) (t r : ℕ → ℝ) : Prop where
  hr : ∀ i ∈ range m, 0 < r i
  hu : ∀ i ∈ range m, r i < 1
  htr : ∀ i ∈ range m, r i*(t i)^2 = (1-r i)^2
  ht : ∀ i ∈ range m, 0 ≤ t i
  ht2 : ∀ i ∈ range m, t i ≤ 2
  small : ∀ i ∈ range m, t i ≤ ((22/7)/((m:ℝ)+1))*((i:ℝ)+1)
  hc : ∀ i ∈ range m, ∀ j ≤ m, |C i j| ≤ 1
  eigen : ∀ i ∈ range m, ∀ y ≤ m,
    2*C i y - C i (y-1) - C i (min (y+1) m) = (t i)^2 * C i y
  complete : ∀ j ≤ m, ∀ y ≤ m, (2/((m:ℝ)+1)) * (∑ i ∈ range m, C i y * C i j)
    = (if y = j then 1 else 0) - 1/((m:ℝ)+1)
  decay : ∀ i ∈ range m, (r i)^(m+1) ≤ 1/5
  separated : ∀ D : ℕ, 0 < D → 2*D ≤ m+1 →
    ∃ q : ℝ, 0 ≤ q ∧
      (let z := 7*(D:ℝ)/(4*((m:ℝ)+1))
       q*(1+z/2+z^2/12) ≤ 1-z/2+z^2/12) ∧
      ∀ i ∈ range m, (r i)^D ≤ q^(i+1)

variable {m x D : ℕ} {C : ℕ → ℕ → ℝ} {t r : ℕ → ℝ}

def rho (r : ℕ → ℝ) (i : ℕ) (x : ℕ) (b : Grid.Node m → ℝ) (C : ℕ → ℕ → ℝ) :=
  ∑ s, b s * (C i s.2.val * green (r i) (m+1) x s.1.val)

def expansion (C : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (b : Grid.Node m → ℝ) (x y : ℕ) :=
  series m ((m:ℝ)+1) (fun i => (C i (y+1) - C i y) * rho r i x b C)

def contactDiag (m : ℕ) (C : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (x : ℕ) :=
  series m ((m:ℝ)+1) (fun i => (C i 1 - C i 0)^2 * green (r i) (m+1) x x)

theorem contact_dipole (x : Fin (m+1)) (hm : 0 < m) (C : ℕ → ℕ → ℝ) (r : ℕ → ℝ) :
    expansion C r (MeshEnergy.dipole ((x,⟨1,by omega⟩) : Grid.Node m) (x,0)) x.val 0 =
      contactDiag m C r x.val := by
  unfold expansion contactDiag series
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only [rho]
  rw [← MeshEnergy.work, MeshEnergy.dipole_work]
  simp
  ring

lemma masked {T : Type*} [Fintype T] (b : T → ℝ) (f g : T → ℝ) :
    (∑ i, b i * (f i * if b i = 0 then 0 else g i)) = ∑ i, b i * (f i * g i) := by
  apply sum_congr rfl
  intro i _
  by_cases h : b i = 0 <;> simp [h]

lemma aggregate (H : Bands m C t r) {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ i ∈ range m, (r i)^D ≤ q^(i+1))
    (hx : D ≤ x) (hx' : x+1+D ≤ m) (b : Grid.Node m → ℝ)
    (hb : ∑ s, |b s| ≤ 2)
    (hs : ∀ s, b s ≠ 0 → s.1.val+D ≤ x ∨ x+1+D ≤ s.1.val)
    (i : ℕ) (hi : i ∈ range m) :
    |t i * rho r i x b C| ≤ (5/2)*q^(i+1) ∧
    |t i * rho r i (x+1) b C| ≤ (5/2)*q^(i+1) ∧
    |rho r i x b C - rho r i (x+1) b C| ≤ 2*q^(i+1) := by
  let G (u : ℕ) (s : Grid.Node m) := if b s = 0 then 0 else green (r i) (m+1) u s.1.val
  have hv (s : Grid.Node m) :
      |t i * G x s| ≤ (5/4)*q^(i+1) ∧
      |t i * G (x+1) s| ≤ (5/4)*q^(i+1) ∧
      |G x s - G (x+1) s| ≤ q^(i+1) := by
    by_cases h : b s = 0
    · simp [G,h]
      positivity
    · simp only [G,if_neg h]
      obtain ⟨h1,h2,h3,_⟩ := green_estimates (H.hr i hi) (H.hu i hi) (H.ht i hi)
        (H.htr i hi) (H.decay i hi) (hQ i hi) hx (by omega) s.1.isLt (hs s h)
      exact ⟨h1,h2,h3⟩
  have hv' := two_columns b (fun s => C i s.2.val) (G x) (G (x+1))
    (t:=t i) (q:=q^(i+1)) (by positivity) hb
    (fun s => H.hc i hi _ (Nat.le_of_lt_succ s.2.isLt))
    (fun s => (hv s).1) (fun s => (hv s).2.1) (fun s => (hv s).2.2)
  have hg (u : ℕ) : (∑ s, b s * (C i s.2.val * G u s)) = rho r i u b C :=
    masked b (fun s => C i s.2.val) (fun s => green (r i) (m+1) u s.1.val)
  simpa only [hg] using hv'

lemma first_two (H : Bands m C t r) (hm : 2 ≤ m) (i : ℕ) (hi : i ∈ range m) :
    |C i 1-C i 0| ≤ (t i)^2 ∧ |C i 1-C i 0| ≤ 2 ∧
    |1-(t i)^2/2| ≤ 1 ∧
    C i 2-C i 1 = 2 * ((C i 1-C i 0)*(1-(t i)^2/2)) := by
  have h0 := H.eigen i hi 0 (by omega)
  have h1 := H.eigen i hi 1 (by omega)
  rw [min_eq_left (by omega)] at h0 h1
  have ha : C i 1 - C i 0 = -((t i)^2 * C i 0) := by
    norm_num at h0
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [ha,abs_neg,abs_mul,abs_sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (H.hc i hi 0 (by omega))
  · linarith only [abs_sub (C i 1) (C i 0), H.hc i hi 0 (by omega), H.hc i hi 1 (by omega)]
  · rw [abs_le]
    have ht := pow_le_pow_left₀ (H.ht i hi) (H.ht2 i hi) 2
    constructor <;> linarith [sq_nonneg (t i)]
  · norm_num at h0 h1
    linarith only [h0,h1]

open Grid

/-- For an actual edge load the two factors on each mode coincide. -/
lemma actual_diag (H : Bands m C t r) (hm : 0 < m)
    {p : Edge → Grid.Field} (hp : Dipoles m p) (i : ℕ) (hi : i ≤ m) :
    resistance p (.Vt i 0) = contactDiag m C r i := by
  let k : Fin (m+1) := ⟨i,by omega⟩
  let s : Node m := (k,⟨1,by omega⟩)
  let s' : Node m := (k,0)
  have hb (v : Grid.Field) : E m (p (.Vt i 0)) v =
      ∑ j, MeshEnergy.dipole s s' j * sample m v j := by
    rw [hp (.Vt i 0) ⟨hi,hm⟩, ← MeshEnergy.work, MeshEnergy.dipole_work]
    rfl
  exact (voltage_expansion hm hi hm C t r H.hr H.hu H.htr H.eigen H.complete
    _ _ hb).trans (contact_dipole k hm C r)

theorem represented (H : Bands m C t r) (hd : 0 < D) (hx : D ≤ x) (hx' : x+1+D ≤ m)
    {p : Edge → Grid.Field} (hp : Dipoles m p)
    (b : Node m → ℝ) (u : Grid.Field)
    (hu : ∀ v, E m u v = ∑ s, b s * sample m v s)
    (hb : ∑ s, |b s| ≤ 2)
    (hs : ∀ s, b s ≠ 0 → s.1.val+D ≤ x ∨ x+1+D ≤ s.1.val) :
    Representation x (resistance p) (fun e => drop e u) D := by
  have hm : 2 ≤ m := by omega
  have hmode (i y : ℕ) (hi : i ≤ m) (hy : y < m) :
      drop (.Vt i y) u = expansion C r b i y :=
    voltage_expansion (by omega) hi hy C t r H.hr H.hu H.htr H.eigen H.complete b u hu
  obtain ⟨q,hq,hz,hQ⟩ := H.separated D hd (by omega)
  have hagg := aggregate H hq hQ hx hx' b hb hs
  let F : Modes m ((m:ℝ)+1) D q :=
    { t := t
      h := fun i => C i 1 - C i 0
      c := fun i => 1-(t i)^2/2
      X := fun i => rho r i x b C
      Y := fun i => rho r i (x+1) b C
      diag := fun i => green (r i) (m+1) x x - green (r i) (m+1) (x+1) (x+1)
      hN := by positivity
      hD := by exact_mod_cast hd
      half := by exact_mod_cast (by omega : 2*D ≤ m+1)
      hq := hq
      decay := hz
      ht := H.ht
      small := H.small
      hh := fun i hi => (first_two H hm i hi).1
      hh' := fun i hi => (first_two H hm i hi).2.1
      hc := fun i hi => (first_two H hm i hi).2.2.1
      cancel := by intro i _; ring
      hx := fun i hi => (hagg i hi).1
      hy := fun i hi => (hagg i hi).2.1
      hxy := fun i hi => (hagg i hi).2.2
      hdiag := fun i hi => green_diagonal (H.hr _ hi) (H.hu _ hi) (hQ _ hi) hx (by omega) }
  refine ⟨_,_,_,F,hmode x 0 (by omega) (by omega),
    hmode (x+1) 0 (by omega) (by omega),?_,?_⟩
  · dsimp only
    rw [hmode x 1 (by omega) (by omega)]
    simp only [expansion, Modes.deep, F, series]
    rw [mul_left_comm, mul_sum (range m) _ 2]
    congr 1
    exact sum_congr rfl fun i hi => by
      dsimp
      rw [(first_two H hm i hi).2.2.2]
      ring
  · rw [actual_diag H (by omega) hp x (by omega), actual_diag H (by omega) hp (x+1) (by omega)]
    simp only [contactDiag, Modes.deltaR, F, series_sub, mul_sub]

/-- With a cosine basis and decay rates as in Bands, every such family
of genuine Kirchhoff tests has two explicit indistinguishability bounds. -/
theorem sparse_from_bands {k : ℕ} {L : Type*} (H : Bands m C t r)
    (S : Finset ℕ) (hs : S.card ≤ 2*k) (hd : 0 < radius m k)
    (b : L → Node m → ℝ) (u : L → Grid.Field)
    (hu : ∀ j v, E m (u j) v = ∑ s, b j s * sample m v s)
    (hb : ∀ j, ∑ s, |b j s| ≤ 2)
    (hsupp : ∀ j s, b j s ≠ 0 → s.1.val ∈ S) :
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
      IndistinguishableBelow m u e f 1 1 (800/(radius m k:ℝ)^5) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
        IndistinguishableBelow m u e g d d' (610/(radius m k:ℝ)^6)) := by
  have hm : 0 < m := by
    by_contra h
    simp [show m = 0 by omega, radius] at hd
  obtain ⟨p,hp⟩ := dipoles_exist hm
  refine sparse_physical S hs hd u hp ?_
  intro x hx hx' hgap j
  exact represented H hd hx hx' hp (b j) (u j) (hu j) (hb j)
    (fun s h => hgap _ (hsupp j s h))

#print axioms represented
#print axioms sparse_from_bands
end Blind

import Cube
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
# Balanced drives have a unique grounded response in both damaged cubes

Ground the accessible vertex opposite the hidden corner. Add a unit shunt
there to form an invertible matrix. Under a balanced load the current in
this shunt vanishes. All proofs below are for every side length n + 2.
-/

noncomputable section
namespace HiddenCorner.Cube

variable {n : ℕ}

def reference (n : ℕ) : Face n := (far n, far n)
def ground (n : ℕ) : V n := onFace (reference n)

theorem sum_inject (b : Face n → ℝ) :
    (∑ x, inject b x) = ∑ s, b s := by
  have hi : Function.Injective (onFace (n := n)) := by
    intro s t h
    exact congrArg (fun x : V n => (x.val.1,x.val.2.1)) h
  let face := Finset.univ.image (onFace (n := n))
  have he : (∑ x ∈ face, inject b x) = ∑ x, inject b x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    unfold inject
    apply if_neg
    intro h
    apply hx
    refine Finset.mem_image.mpr ⟨(x.val.1,x.val.2.1),Finset.mem_univ _,?_⟩
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl h.symm))
  rw [← he]
  unfold face
  rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
  apply Finset.sum_congr rfl
  intro s _
  simp [inject,onFace]

def voltageDrop (e : E n) (u : V n → ℝ) : ℝ := u e.val.1 - u e.val.2

theorem flat_core (u : V n → ℝ) (h : ∀ e, voltageDrop e u = 0) (x : V n) :
    u x = u (ground n) := by
  induction x using (measure (fun x : V n => remaining x.val)).wf.induction with
  | h x ih =>
    rcases up_or_at_top x.val with ⟨y,s⟩ | eq
    · let z : V n := ⟨y, step_ne s⟩
      let e : E n := ⟨(x,z),s⟩
      have hxz : u x = u z := sub_eq_zero.mp (h e)
      exact hxz.trans (ih z (step_decreases s))
    · exact congrArg u (Subtype.ext eq)

theorem core_energy (u v : V n → ℝ) :
    energy (core n) u v = ∑ e, voltageDrop e u * voltageDrop e v := by
  simp [energy, core, voltageDrop]

theorem zero_shunted_energy (u : V n → ℝ)
    (h : energy (core n) u u + u (ground n) * u (ground n) = 0) : u = 0 := by
  rw [core_energy] at h
  have h1 : 0 ≤ ∑ e, voltageDrop e u * voltageDrop e u :=
    Finset.sum_nonneg fun e _ => mul_self_nonneg _
  have h2 := mul_self_nonneg (u (ground n))
  have hz : (∑ e, voltageDrop e u * voltageDrop e u) = 0 := by linarith
  have hg : u (ground n) = 0 := mul_self_eq_zero.mp (by linarith)
  have hd (e : E n) : voltageDrop e u = 0 :=
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_self_nonneg (voltageDrop i u))).mp hz e (Finset.mem_univ _))
  funext x
  exact (flat_core u hd x).trans hg

def spike (x y : V n) : ℝ := if x = y then 1 else 0

theorem spike_work (x : V n) (u : V n → ℝ) : work (spike x) u = u x := by
  simp [work, spike, ite_mul]

def incidence (e : E n) (x : V n) : ℝ := spike e.val.1 x - spike e.val.2 x

theorem incidence_work (e : E n) (u : V n → ℝ) : work (incidence e) u = voltageDrop e u := by
  unfold work incidence
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (spike_work e.val.1 u) (spike_work e.val.2 u)

def shunted (n : ℕ) : (V n → ℝ) →ₗ[ℝ] (V n → ℝ) where
  toFun u x := (∑ e : E n, voltageDrop e u * incidence e x) + u (ground n) * spike (ground n) x
  map_add' u v := by
    funext x
    simp only [voltageDrop, Pi.add_apply, add_sub_add_comm, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a u := by
    funext x
    simp only [voltageDrop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub,
      mul_assoc, ← Finset.mul_sum, mul_add]

theorem shunted_work (u v : V n → ℝ) :
    work (shunted n u) v = energy (core n) u v + u (ground n) * v (ground n) := by
  change (∑ x, ((∑ e : E n, voltageDrop e u * incidence e x) +
    u (ground n) * spike (ground n) x) * v x) = _
  rw [core_energy]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.mul_sum]
    exact congrArg (voltageDrop e u * ·) (incidence_work e v)
  · rw [← Finset.mul_sum]
    exact congrArg (u (ground n) * ·) (spike_work (ground n) v)

theorem shunted_injective (n : ℕ) : Function.Injective (shunted n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply zero_shunted_energy
  rw [← shunted_work, hu]
  simp [work]

theorem shunted_solution (u : V n → ℝ) (b : Face n → ℝ) (hb : ∑ s, b s = 0)
    (hu : shunted n u = inject b) :
    SolvesCore (core n) (inject b) u ∧ u (ground n) = 0 := by
  have h := shunted_work u (fun _ => 1)
  rw [hu, core_energy] at h
  have hsum : (∑ x, inject b x) = 0 := (sum_inject b).trans hb
  have hg : u (ground n) = 0 := by
    simpa [work, voltageDrop, hsum] using h.symm
  refine ⟨?_,hg⟩
  intro v
  simpa [hu, hg] using (shunted_work u v).symm

theorem solution_shunted (u : V n → ℝ) (b : Face n → ℝ)
    (h : SolvesCore (core n) (inject b) u) (hg : u (ground n) = 0) :
    shunted n u = inject b := by
  funext x
  have he := shunted_work u (spike x)
  rw [hg, zero_mul, add_zero, h] at he
  simpa [work, spike, mul_ite] using he

/-- The response relation is nonempty and single-valued once the face
    reference is pinned. The value is shared by every surviving spoke. -/
theorem unique_response (b : Face n → ℝ) (hb : ∑ s, b s = 0) :
    ∃ v : Face n → ℝ, v (reference n) = 0 ∧
      ∀ (j : Fin 3) (w : Face n → ℝ), (FaceData j b w ∧ w (reference n) = 0) ↔ w = v := by
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (shunted_injective n) (inject b)
  obtain ⟨hcore, hg⟩ := shunted_solution u b hb hu
  refine ⟨fun s => u (onFace s), hg, ?_⟩
  intro j w
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hz⟩
    have htcore := (leaf_iff (core n) (ports n) j 1 (inject b) t).mp ht
    have eq := shunted_injective n ((solution_shunted t b htcore hz).trans hu.symm)
    rw [eq]
  · rintro rfl
    exact ⟨⟨u, (leaf_iff (core n) (ports n) j 1 (inject b) u).mpr hcore, rfl⟩, hg⟩

end HiddenCorner.Cube

#print axioms HiddenCorner.Cube.unique_response

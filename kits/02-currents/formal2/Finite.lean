import Profile
import Mathlib.Data.Finset.Max

/-!
# Finite search over bodies with iteratively profiled contacts

The approximation parameter δ here measures net spacing in the model's
body metric, which may already weight the physical parameters. It does
not denote the physical radius of an inclusion.
-/

noncomputable section
namespace Electrode.Model

variable {X C B E : Type*} [MetricSpace X] [MetricSpace C]
    [NormedAddCommGroup B] [NormedAddCommGroup E]
    (M : Model X C B E)

/-- One uniform iteration count suffices on a finite candidate list.
This uses the largest observed initial residual, and does not assume
bounded contact parameters. -/
theorem stop_finite (S : Finset X) (hS : S.Nonempty) (v : E) (start : X → C)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n : ℕ, ∀ y ∈ S, M.residual y v (M.run y v (start y) n) ≤ ρ := by
  obtain ⟨j, _, hj⟩ := S.exists_max_image (fun y => M.residual y v (start y)) hS
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one M.hk M.hk1).mul_const
      (M.residual j v (start j))
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hρ)).exists
  refine ⟨n, fun y hy => ?_⟩
  exact (M.residual_run y v (start y) n).trans
    ((mul_le_mul_of_nonneg_left (hj y hy) (pow_nonneg M.hk n)).trans hn.le)

/-- Budget for the difference in the first data block. ε and η are
measurement bounds, L is an upper Lipschitz constant for the first block,
ρ is a contact stopping tolerance and ξ is a near-minimization tolerance. -/
def firstBudget (L δ ε η ρ ξ : ℝ) : ℝ :=
  ε + (ε + (L*δ + M.b * ((η + ρ + M.d*δ) / (1-M.k))) + ξ)

/-- A near-minimizer selected by the first channel with each contact
profile computed to residual ρ. Only one nearby comparison body is needed. -/
theorem near_fit
    {x y j : X} {z w t : C} {u : B} {v : E} {L δ ε η ρ ξ : ℝ}
    (hL : 0 ≤ L)
    (upper : ∀ x y z w, dist (M.P x z) (M.P y w) ≤ L*dist x y + M.b*dist z w)
    (hp : dist (M.P x z) u ≤ ε) (hq : dist (M.Q x z) v ≤ η)
    (hj : dist x j ≤ δ) (ht : M.residual j v t ≤ ρ)
    (hw : M.residual y v w ≤ ρ)
    (hmin : dist (M.P y w) u ≤ dist (M.P j t) u + ξ) :
    dist x y ≤ ((1-M.k) * M.firstBudget L δ ε η ρ ξ + M.b * (η+ρ)) /
       M.margins.det ∧
    dist z w ≤ (M.d * M.firstBudget L δ ε η ρ ξ + (M.gain-M.loss) * (η+ρ)) /
       M.margins.det := by
  have hdist : dist z t ≤ (η + ρ + M.d*δ) / (1-M.k) := by
    have hh := M.profile_comparison x j (M.Q x z) v z t
    have he : M.residual x (M.Q x z) z = 0 := by
      rw [residual, M.step_exact, dist_self]
    rw [he,add_zero] at hh
    apply (le_div_iff₀ (sub_pos.mpr M.hk1)).mpr
    rw [mul_comm]
    exact hh.trans (add_le_add (add_le_add hq ht) (mul_le_mul_of_nonneg_left hj M.hd))
  have hc := (upper x j z t).trans (add_le_add (mul_le_mul_of_nonneg_left hj hL)
    (mul_le_mul_of_nonneg_left hdist M.hb))
  have hfit : dist (M.P y w) u ≤
      ε + (L*δ + M.b*((η+ρ+M.d*δ)/(1-M.k))) + ξ := by
    have hh := dist_triangle_left (M.P j t) u (M.P x z)
    linarith only [hh, hc, hp, hmin]
  exact M.profile_fit hp hq hfit hw

/-- Existence of a finite stopping count followed by an exhaustive, global
minimum over the given finite set. For every minimizer at that count
the displayed parameter estimates hold. -/
theorem finite_recovery (S : Finset X) (start : X → C)
    {x : X} {z : C} {u : B} {v : E} {L δ ε η ρ : ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ)
    (upper : ∀ x y z w, dist (M.P x z) (M.P y w) ≤ L*dist x y + M.b*dist z w)
    (hp : dist (M.P x z) u ≤ ε) (hq : dist (M.Q x z) v ≤ η)
    (net : ∃ j ∈ S, dist x j ≤ δ) :
    ∃ n : ℕ,
      let w := fun y => M.run y v (start y) n
      let score := fun y => dist (M.P y (w y)) u
      (∀ y ∈ S, M.residual y v (w y) ≤ ρ) ∧
      (∃ y ∈ S, ∀ j ∈ S, score y ≤ score j) ∧
      (∀ y ∈ S, (∀ j ∈ S, score y ≤ score j) →
        dist x y ≤ ((1-M.k) * M.firstBudget L δ ε η ρ 0 + M.b * (η+ρ)) /
          M.margins.det ∧
        dist z (w y) ≤ (M.d * M.firstBudget L δ ε η ρ 0 + (M.gain-M.loss) * (η+ρ)) /
          M.margins.det) := by
  obtain ⟨j,hj,hnear⟩ := net
  have hS : S.Nonempty := ⟨j,hj⟩
  obtain ⟨n,hn⟩ := M.stop_finite S hS v start hρ
  refine ⟨n, hn, S.exists_min_image _ hS, ?_⟩
  intro y hy hm
  apply M.near_fit hL upper hp hq hnear (hn j hj) (hn y hy)
  rw [add_zero]
  exact hm j hj

end Electrode.Model
#print axioms Electrode.Model.stop_finite
#print axioms Electrode.Model.near_fit
#print axioms Electrode.Model.finite_recovery

import Bridge
import Decode

/-!
# From side estimates to a simultaneous bound for every boundary drive

The transverse expansion supplies bounds on the two vertical sides,
and on first horizontal differences along the two remaining sides.
Telescoping propagates these bounds around the whole boundary. All
readings below allow the same choice of two candidate edge locations.
-/
noncomputable section
namespace Blind
open Grid Finset
set_option maxHeartbeats 1200000
variable {m : ℕ} {u v : Grid.Field}

private lemma rimWalk {a b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j| ≤ a)
    (h1 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |u (i+1) j-u i j| ≤ b)
    {x y : ℕ} (h : Rim m x y) :
    |u x y| ≤ a+(m:ℝ)*b := by
  obtain ⟨hx,hy,hside⟩ := h
  by_cases hv : x=0 ∨ x=m
  · exact (h0 x hv y hy).trans (le_add_of_nonneg_right (by positivity))
  have hh : y=0 ∨ y=m := by omega
  have aux (k : ℕ) (hk : k ≤ m) : |u k y| ≤ a + (k:ℝ)*b := by
    induction k with
    | zero => simpa using h0 0 (.inl rfl) y hy
    | succ k ih =>
      have ht : |u (k+1) y| ≤ |u (k+1) y-u k y|+|u k y| := by
        simpa only [sub_add_cancel] using abs_add_le (u (k+1) y-u k y) (u k y)
      push_cast
      linarith only [ht,h1 k hk y hh, ih (by omega)]
  exact (aux x hx).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) hb))

theorem center_rim
    (h1 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j| ≤ 100/((m:ℝ)+1))
    (h2 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |v i j| ≤ 100/((m:ℝ)+1))
    (h3 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j-v i j| ≤ 400/((m:ℝ)+1)^2)
    (h4 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |u (i+1) j-u i j| ≤ 200/((m:ℝ)+1)^2)
    (h5 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |v (i+1) j-v i j| ≤ 200/((m:ℝ)+1)^2)
    (h6 : ∀ i < m, ∀ j, (j=0 ∨ j=m) →
      |(u (i+1) j-u i j) - (v (i+1) j-v i j)| ≤ 20000/((m:ℝ)+1)^3)
    (s : Node m) (hs : Rim m s.1.val s.2.val) :
    |sample m u s| ≤ 300/((m:ℝ)+1) ∧
    |sample m v s| ≤ 300/((m:ℝ)+1) ∧
    |sample m u s - sample m v s| ≤ 20400/((m:ℝ)+1)^2 := by
  have h : 100/((m:ℝ)+1)+m*(200/((m:ℝ)+1)^2) ≤ 300/((m:ℝ)+1) := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < ((m:ℝ)+1)^2 by positivity]
  refine ⟨(rimWalk (by positivity) h1 h4 hs).trans h,
    (rimWalk (by positivity) h2 h5 hs).trans h, ?_⟩
  have ht : 400/((m:ℝ)+1)^2+m*(20000/((m:ℝ)+1)^3) ≤ 20400/((m:ℝ)+1)^2 := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < ((m:ℝ)+1)^4 by positivity]
  apply le_trans _ ht
  apply rimWalk (u:=fun i j => u i j-v i j) (by positivity) h3 _ hs
  intro i hi j hj
  rw [show (u (i+1) j-v (i+1) j)-(u i j-v i j) =
    (u (i+1) j-u i j)-(v (i+1) j-v i j) by ring]
  exact h6 i hi j hj

private lemma productClose {g x y N : ℝ} (hn : 0 < N) (hg : |g| ≤ 4)
    (hx : |x| ≤ 600/N) (hy : |y| ≤ 600/N)
    (hxy : |x-y| ≤ 40800/N^2) :
    |g*x^2-g*y^2| < 200000000 / N^3 := by
  have hs : |x+y| ≤ 1200/N := by
    apply (abs_add_le x y).trans
    rw [show (1200:ℝ)/N = 600/N+600/N by ring]
    exact add_le_add hx hy
  rw [←mul_sub, sq_sub_sq, abs_mul, abs_mul]
  apply lt_of_le_of_lt (mul_le_mul hg (mul_le_mul hs hxy (by positivity)
    (by positivity)) (by positivity) (by norm_num))
  rw [show (4:ℝ)*(1200/N*(40800/N^2)) = 195840000/N^3 by ring]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

private lemma loadAbs (b : Node m → ℝ) (hb : ∑ s, |b s| ≤ 2)
    (hr : ∀ s, b s ≠ 0 → Rim m s.1.val s.2.val)
    (F : Node m → ℝ) {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ s : Node m, Rim m s.1.val s.2.val → |F s| ≤ L) :
    |∑ s, b s * F s| ≤ 2*L := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hl)
  rw [sum_mul]
  refine sum_le_sum fun s _ => ?_
  by_cases h : b s = 0
  · simp [h]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf s (hr s h)) (abs_nonneg _)

theorem center_load
    (hm : 3 ≤ m)
    (h1 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j| ≤ 100/((m:ℝ)+1))
    (h2 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |v i j| ≤ 100/((m:ℝ)+1))
    (h3 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j-v i j| ≤ 400/((m:ℝ)+1)^2)
    (h4 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |u (i+1) j-u i j| ≤ 200/((m:ℝ)+1)^2)
    (h5 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |v (i+1) j-v i j| ≤ 200/((m:ℝ)+1)^2)
    (h6 : ∀ i < m, ∀ j, (j=0 ∨ j=m) →
      |(u (i+1) j-u i j) - (v (i+1) j-v i j)| ≤ 20000/((m:ℝ)+1)^3)
    (b : Node m → ℝ) (hb : ∑ s, |b s| ≤ 2)
    (hr : ∀ s, b s ≠ 0 → Rim m s.1.val s.2.val) {g : ℝ} (hg : |g| ≤ 4) :
    |g*(∑ s, b s * sample m u s)^2-g*(∑ s, b s * sample m v s)^2| <
    200000000 / ((m:ℝ)+1)^3 := by
  have h := center_rim h1 h2 h3 h4 h5 h6
  have hn : 0 < (m:ℝ)+1 := by
    exact add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hm)) one_pos
  apply productClose hn hg
  · apply (loadAbs b hb hr _ _ (fun s hs => (h s hs).1)).trans
    · exact le_of_eq (by ring)
    · positivity
  · apply (loadAbs b hb hr _ _ (fun s hs => (h s hs).2.1)).trans
    · exact le_of_eq (by ring)
    · positivity
  · rw [← sum_sub_distrib]
    simp only [← mul_sub]
    apply (loadAbs b hb hr (fun s => sample m u s-sample m v s) _
      (fun s hs => (h s hs).2.2)).trans
    · exact le_of_eq (by ring)
    · positivity

theorem center_finish
    (hm : 3 ≤ m)
    (h1 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j| ≤ 100/((m:ℝ)+1))
    (h2 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |v i j| ≤ 100/((m:ℝ)+1))
    (h3 : ∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j-v i j| ≤ 400/((m:ℝ)+1)^2)
    (h4 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |u (i+1) j-u i j| ≤ 200/((m:ℝ)+1)^2)
    (h5 : ∀ i < m, ∀ j, (j=0 ∨ j=m) → |v (i+1) j-v i j| ≤ 200/((m:ℝ)+1)^2)
    (h6 : ∀ i < m, ∀ j, (j=0 ∨ j=m) →
      |(u (i+1) j-u i j) - (v (i+1) j-v i j)| ≤ 20000/((m:ℝ)+1)^3)
    (s t : Node m) (hs : Rim m s.1.val s.2.val) (ht : Rim m t.1.val t.2.val)
    {g : ℝ} (hg : |g| ≤ 4) :
    |g*(volt s t u)^2-g*(volt s t v)^2| < 200000000 / ((m:ℝ)+1)^3 := by
  have h := center_rim h1 h2 h3 h4 h5 h6
  have hn : 0 < (m:ℝ)+1 := by
    exact add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hm)) one_pos
  unfold volt
  apply productClose hn hg
  · apply (abs_sub _ _).trans
    rw [show (600:ℝ)/((m:ℝ)+1) = 300/((m:ℝ)+1)+300/((m:ℝ)+1) by ring]
    exact add_le_add (h s hs).1 (h t ht).1
  · apply (abs_sub _ _).trans
    rw [show (600:ℝ)/((m:ℝ)+1) = 300/((m:ℝ)+1)+300/((m:ℝ)+1) by ring]
    exact add_le_add (h s hs).2.1 (h t ht).2.1
  · rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    rw [show (40800:ℝ)/((m:ℝ)+1)^2 =
      20400/((m:ℝ)+1)^2+20400/((m:ℝ)+1)^2 by ring]
    exact add_le_add (h s hs).2.2 (h t ht).2.2

#print axioms center_rim
#print axioms center_load
#print axioms center_finish
end Blind

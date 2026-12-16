import Coupling
import Expansion

/-!
# Central twin faults: bounds on dipole potentials along the boundary

The middle columns are one or two lattice units apart. At a vertical
side we estimate the potential itself by a separated Green series.
At a horizontal side reciprocity lets us estimate consecutive potential
differences by a separated series on the transposed grid.
-/
namespace Blind
open Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {m D : ℕ} {C : ℕ → ℕ → ℝ} {t r : ℕ → ℝ}

lemma close_moments (H : Bands m C t r) (hd : 0 < D)
    (hh : 2*D ≤ m+1) (hl : m+1 ≤ 8*D) :
    ∃ q : ℝ, 0 ≤ q ∧ (∀ i ∈ range m, (r i)^D ≤ q^(i+1)) ∧
    (∑ i ∈ range m, ((i:ℝ)+1)^1 * q^(i+1)) ≤ 25 ∧
    (∑ i ∈ range m, ((i:ℝ)+1)^2 * q^(i+1)) ≤ 300 := by
  obtain ⟨q,hq,ha,hQ⟩ := H.separated D hd hh
  let z := 7*(D:ℝ)/(4*((m:ℝ)+1))
  have hz : 1/5 ≤ z := by
    have h₁ : (m:ℝ)+1 ≤ 8*D := by exact_mod_cast hl
    unfold z
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hp : 0 < z := by linarith
  have hzt : z ≤ 7/8 := by
    have h₁ : 2*(D:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hh
    unfold z
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨h₁,h₂,_⟩ := moments m hq hp hzt ha
  refine ⟨q,hq,hQ,h₁.trans ?_,h₂.trans ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hz 2]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hz 3]

lemma four_small (H : Bands m C t r) (p : ℕ) (hp : p ∈ range m) :
    t p ≤ (4/((m:ℝ)+1))*((p:ℝ)+1) := by
  apply (H.small p hp).trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

lemma center_swap (m x y i j : ℕ) (C : ℕ → ℕ → ℝ) (r : ℕ → ℝ) :
    vertical m x y C r i j = vertical m i y C r x j := by
  unfold vertical
  congr 1
  exact sum_congr rfl fun p _ => by rw [green_symm (r p) (m+1) x i]

lemma center_values (hm : 3 ≤ m) (H : Bands m C t r)
    (hc : ∀ p ∈ range m, ∀ j < m, |C p (j+1)-C p j| ≤ t p)
    {x y i j : ℕ} (hx : D ≤ x) (hx' : x+D ≤ m)
    (hD : m+1 ≤ 8*D) (hy : y < m) (hi : i=0 ∨ i=m) (hj : j ≤ m) :
    |vertical m x y C r i j| ≤ 100/((m:ℝ)+1) := by
  obtain ⟨q,hq,hQ,h₁,_⟩ := close_moments H (by omega) (by omega) hD
  let N := (m:ℝ)+1
  have hn : 0 < N := by unfold N; positivity
  change |series m N _| ≤ 100/N
  have hl : (2/N)*(5/4)*25 ≤ 100/N := by
    field_simp
    norm_num
    rw [div_le_div_iff₀ (by positivity) hn]
    linarith
  apply le_trans _ hl
  apply dominate hn (by norm_num) _ h₁
  intro p hp
  have hG := green_le (i:=x) (j:=i) (H.hr p hp) (H.hu p hp)
      (H.ht p hp) (H.htr p hp) (by omega) (by omega) (H.decay p hp)
      (hQ p hp) (by omega) (by omega) (by omega)
  rw [abs_mul,abs_mul]
  calc
    _ ≤ t p * (1 * |green (r p) (m+1) x i|) :=
      mul_le_mul (hc p hp _ hy) (mul_le_mul_of_nonneg_right (H.hc p hp _ hj)
        (abs_nonneg _)) (by positivity) (H.ht p hp)
    _ = |t p * green (r p) (m+1) x i| := by rw [one_mul,abs_mul,abs_of_nonneg (H.ht p hp)]
    _ ≤ _ := by
      apply hG.trans
      rw [pow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) p])
        (by positivity)

lemma center_steps (hm : 3 ≤ m) (H : Bands m C t r)
    (hc : ∀ p ∈ range m, ∀ j < m, |C p (j+1)-C p j| ≤ t p)
    {x y i j : ℕ} (hx : D ≤ x) (hx' : x+1+D ≤ m)
    (hD : m+1 ≤ 8*D) (hy : y < m) (hi : i=0 ∨ i=m) (hj : j ≤ m) :
    |vertical m x y C r i j - vertical m (x+1) y C r i j| ≤ 200/((m:ℝ)+1)^2 := by
  obtain ⟨q,hq,hQ,h₁,_⟩ := close_moments H (by omega) (by omega) hD
  let N := (m:ℝ)+1
  have hn : 0 < N := by unfold N; positivity
  change |series m N _ - series m N _| ≤ 200/N^2
  rw [series_sub]
  have hl : (2/N)*(4/N)*25 ≤ 200/N^2 := by
    field_simp
    norm_num
    rw [sq]
  apply le_trans _ hl
  apply dominate hn (by positivity) _ h₁
  intro p hp
  have hG := green_adjacent (n:=m+1) (i:=x) (j:=i) (H.hr p hp) (H.hu p hp)
    (hQ p hp) (by omega) (by omega) (by omega)
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul]
  apply (mul_le_mul ((hc p hp y hy).trans (four_small H p hp))
    (mul_le_mul (H.hc p hp j hj) hG (abs_nonneg _) (by norm_num))
    (by positivity) (by positivity)).trans
  unfold N
  exact le_of_eq (by ring)

lemma center_mixed (hm : 3 ≤ m) (H : Bands m C t r)
    (hc : ∀ p ∈ range m, ∀ j < m, |C p (j+1)-C p j| ≤ t p)
    {x y i j : ℕ} (hx : D ≤ x) (hx' : x+1+D ≤ m)
    (hD : m+1 ≤ 8*D) (hy : y < m) (hi : i=0 ∨ i=m) (hj : j < m) :
    |(vertical m x y C r i j - vertical m (x+1) y C r i j) -
      (vertical m x y C r i (j+1) - vertical m (x+1) y C r i (j+1))|
       ≤ 10000/((m:ℝ)+1)^3 := by
  obtain ⟨q,hq,hQ,_,h₂⟩ := close_moments H (by omega) (by omega) hD
  let N := (m:ℝ)+1
  have hn : 0 < N := by unfold N; positivity
  change |(series m N _ - series m N _) - (series m N _ - series m N _)| ≤ 10000/N^3
  rw [series_sub,series_sub,series_sub]
  have hl : (2/N)*(4/N)^2*300 ≤ 10000/N^3 := by
    field_simp
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < N^3 by positivity]
  apply le_trans _ hl
  apply dominate hn (by positivity) _ h₂
  intro p hp
  have hG := green_adjacent (n:=m+1) (i:=x) (j:=i) (H.hr p hp) (H.hu p hp)
    (hQ p hp) (by omega) (by omega) (by omega)
  simp only [←mul_sub]
  rw [←sub_mul,abs_mul,abs_mul,abs_sub_comm (C p j)]
  apply (mul_le_mul ((hc p hp y hy).trans (four_small H p hp))
    (mul_le_mul ((hc p hp j hj).trans (four_small H p hp)) hG (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans
  unfold N
  exact le_of_eq (by ring)

lemma two_steps (f : ℕ → ℝ) {x z : ℕ} {a : ℝ}
    (hz : z=x+1 ∨ z=x+2)
    (h : ∀ j, x ≤ j → j < z → |f j - f (j+1)| ≤ a) : |f x - f z| ≤ 2*a := by
  have h₁ := h x le_rfl (by omega)
  rcases hz with h₀|h₀
  · rw [h₀]
    linarith [abs_nonneg (f x - f (x+1))]
  · have h₂ := h (x+1) (by omega) (by omega)
    rw [h₀]
    apply (abs_sub_le _ (f (x+1)) _).trans
    linarith

theorem center_estimates (hm : 3 ≤ m) (H : Bands m C t r)
    (hc : ∀ x ≤ m, ∀ y < m, ∀ i < m, ∀ j ≤ m,
      vertical m x y C r (i+1) j - vertical m x y C r i j =
      vertical m j i C r (y+1) x - vertical m j i C r y x)
    (hc' : ∀ p ∈ range m, ∀ j < m, |C p (j+1) - C p j| ≤ t p) :
    let x := (m-1)/2
    let y := x
    let x' := m-x
    let N := (m:ℝ)+1
    let u := vertical m x y C r
    let v := vertical m x' y C r
    (∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j| ≤ 100/N) ∧
    (∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |v i j| ≤ 100/N) ∧
    (∀ i, (i=0 ∨ i=m) → ∀ j ≤ m, |u i j-v i j| ≤ 400/N^2) ∧
    (∀ i < m, ∀ j, (j=0 ∨ j=m) → |u (i+1) j-u i j| ≤ 200/N^2) ∧
    (∀ i < m, ∀ j, (j=0 ∨ j=m) → |v (i+1) j-v i j| ≤ 200/N^2) ∧
    (∀ i < m, ∀ j, (j=0 ∨ j=m) →
      |(u (i+1) j-u i j) - (v (i+1) j-v i j)| ≤ 20000/N^3) := by
  intro x y x' N u v
  let D := (m+1)/4
  have hD : m+1 ≤ 8*D := by unfold D; omega
  have hx : D ≤ x := by unfold D x; omega
  have hx' : x'+D ≤ m := by unfold x' x D; omega
  have hxx : x'=x+1 ∨ x'=x+2 := by unfold x' x; omega
  have hy : y < m := by unfold y; omega
  have hy' : y+1+D ≤ m := by unfold y; omega
  have hyp : D ≤ y := hx
  have ha (a : ℕ) (h : a ≤ m) (i : ℕ) (hi : i < m) (j : ℕ) (hj : j=0 ∨ j=m) :
      vertical m a y C r (i+1) j - vertical m a y C r i j =
      vertical m (y+1) i C r j a - vertical m y i C r j a := by
    rw [hc a h y hy i hi j (by omega),center_swap m j i (y+1),center_swap m j i y]
  have hh (a : ℕ) (h : a ≤ m) (i : ℕ) (hi : i < m) (j : ℕ) (hj : j=0 ∨ j=m) :
      |vertical m a y C r (i+1) j - vertical m a y C r i j| ≤ 200/N^2 := by
    rw [ha a h i hi j hj, abs_sub_comm]
    exact center_steps hm H hc' hyp hy' hD hi hj h
  refine ⟨fun _ hi _ hj => center_values hm H hc' hx (by omega) hD hy hi hj,
    fun _ hi _ hj => center_values hm H hc' (by omega) hx' hD hy hi hj,
    ?_,hh x (by omega), hh x' (by omega),?_⟩
  · intro i hi j hj
    have h := two_steps (fun a => vertical m a y C r i j) (a:=200/N^2) hxx
      (fun a h₁ h₂ => center_steps hm H hc' (by omega) (by omega) hD hy hi hj)
    exact h.trans (le_of_eq (by ring))
  · intro i hi j hj
    have h := two_steps
        (fun a => vertical m a y C r (i+1) j - vertical m a y C r i j)
        (a:=10000/N^3) hxx (by
      intro a h₁ h₂
      dsimp only
      rw [ha a (by omega) i hi j hj,ha (a+1) (by omega) i hi j hj]
      have h₃ := center_mixed (j:=a) hm H hc' hyp hy' hD hi hj (by omega)
      rw [←abs_neg]
      convert h₃ using 2
      ring)
    exact h.trans (le_of_eq (by ring))

#print axioms center_estimates
end
end Blind

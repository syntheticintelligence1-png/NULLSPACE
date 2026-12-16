import Decode
import Bridge

/- Polarization bound from actual boundary measurements, followed by
   a finite-grid lower bound valid for distinct faults of unequal sizes. -/
noncomputable section
namespace Grid
open Finset
variable {m : ℕ}
set_option maxHeartbeats 1400000

theorem affineE (m : ℕ) (u p q : Field) (a b c : ℝ) :
    E m u (fun i j => a*p i j + b*q i j + c) =
      a*E m u p + b*E m u q := by
  simp only [E,line,mul_add,mul_sum]
  rw [add_add_add_comm]
  congr 1 <;> rw [← sum_add_distrib] <;> refine sum_congr rfl fun i _ => ?_ <;>
    rw [← sum_add_distrib] <;> refine sum_congr rfl fun j _ => ?_ <;> ring

abbrev Mat := ℕ → ℕ → Field
def D (a : ℝ) (p : Field) : Mat := fun i j x y => a*(p i j-p x y)^2
def contract (m : ℕ) (u v : Field) (M : Mat) :=
  E m u (fun i j => E m v (M i j))

theorem polar {e : Edge} {p : Field} (hp : ∀ v, E m p v = drop e v)
    (a : ℝ) (u v : Field) :
    contract m u v (D a p) = -2*a*drop e u*drop e v := by
  let q : Field := fun x y => (p x y)^2
  have h (i j : ℕ) : E m v (D a p i j) =
      (-2*a*drop e v)*p i j + 0*q i j + a*E m v q := by
    rw [show D a p i j = fun x y =>
      a*q x y + (-2*a*p i j)*p x y + a*(p i j)^2 by funext x y; unfold D q; ring]
    rw [affineE,symmE m v p,hp]; ring
  simp only [contract,h]
  rw [affineE,symmE m u p,hp]; ring

theorem subE (m : ℕ) (u p q : Field) :
    E m u (fun i j => p i j - q i j) = E m u p - E m u q := by
  simpa [sub_eq_add_neg] using affineE m u p q 1 (-1) 0

theorem contractBound {u v : Field} {k l z : ℝ} {M N : Mat}
    (hu : Controlled m u k) (hv : Controlled m v l)
    (hl : 0 ≤ l) (hz : 0 ≤ z)
    (h : ∀ i j x y, Rim m i j → Rim m x y → |M i j x y - N i j x y| ≤ z) :
    |contract m u v M - contract m u v N| ≤ k*(l*z) := by
  unfold contract
  rw [← subE]
  apply hu _ _ (mul_nonneg hl hz)
  intro i j hij
  rw [← subE]
  exact hv _ z hz (fun x y hxy => h i j x y hij hxy)

theorem allSeparation {e f : Edge} {p q : Field} {a b z t : ℝ}
    (he : Good m e) (hb : t ≤ b) (hz : 0 ≤ z)
    (hp : ∀ v, E m p v = drop e v) (hq : ∀ v, E m q v = drop f v)
    (h : ∀ i j x y, Rim m i j → Rim m x y → |D a p i j x y - D b q i j x y| ≤ z)
    (hs : 32*(n m)^3*z < t) : e = f := by
  have hn := npos m
  have aux (v : Field) (l : ℝ) (hv : Controlled m v l) (hl : 0 ≤ l) :
      2*|a*drop e v - b*drop f v| ≤ 4*n m*(l*z) := by
    have H := contractBound (controlU m) hv hl hz h
    rw [polar hp,polar hq,dU,dU,show -2*a*1*drop e v - -2*b*1*drop f v =
       -2*(a*drop e v - b*drop f v) by ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
    exact H
  apply decode he hb
  · have hu := aux U _ (controlU m) (by positivity)
    simp only [dU,mul_one] at hu
    linarith only [mul_le_mul_of_nonneg_left hu hn.le,hs]
  · linarith only [aux V _ (controlV m) (by positivity),hs]
  · linarith only [aux W _ (controlW m) (by positivity),hs]

/-- The existence of a separating ordinary pair comes with witnesses to
    Kirchhoff's equations for all three networks. -/
theorem physicalPair {e f : Edge} {d d' z : ℝ}
    (hm : 0 < m) (he : Good m e) (hf : Good m f) (hne : e ≠ f)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hd' : 0 ≤ d') (hd1' : d' ≤ 1)
    (hz : 0 ≤ z) (hs : 32*(n m)^3*z < d') :
    ∃ (s t : Node m) (u w w' : Field),
       Rim m s.1 s.2 ∧ Rim m t.1 t.2 ∧ s ≠ t ∧
       (∀ v, E m u v = volt s t v) ∧
       (∀ v, E m w v - d*drop e w*drop e v = volt s t v) ∧
       (∀ v, E m w' v - d'*drop f w'*drop f v = volt s t v) ∧
       z < |volt s t w - volt s t w'| := by
  obtain ⟨p,hp,_,_,pe⟩ := grid_pairs hm he hd hd1
  obtain ⟨q,hq,hb,_,pf⟩ := grid_pairs hm hf hd' hd1'
  by_contra bad
  apply hne
  refine allSeparation (a := d / (1-d*drop e p)) he hb hz hp hq ?_ hs
  intro i j x y hij hxy
  let s : Node m := (⟨i,Nat.lt_succ_of_le hij.1⟩,⟨j,Nat.lt_succ_of_le hij.2.1⟩)
  let t : Node m := (⟨x,Nat.lt_succ_of_le hxy.1⟩,⟨y,Nat.lt_succ_of_le hxy.2.1⟩)
  obtain ⟨u,w,hu,hw⟩ := (pe s t).1
  obtain ⟨_,w',_,hw'⟩ := (pf s t).1
  have h : |volt s t w - volt s t w'| ≤ z := by
    by_contra! big
    have hn : s ≠ t := by
      intro heq
      rw [heq] at big
      simp [volt] at big
      linarith
    exact bad ⟨s,t,u,w,w',hij,hxy,hn,hu,hw,hw',big⟩
  rw [show volt s t w - volt s t w' =
    (volt s t w - volt s t u) - (volt s t w' - volt s t u) by ring,
    (pe s t).2 _ _ hu hw,(pf s t).2 _ _ hu hw'] at h
  exact h

#print axioms polar
#print axioms physicalPair
end Grid

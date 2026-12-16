import Chain

/-! The two coefficients affect the numerator and denominator in correlated pairs. -/
namespace Wave

theorem near_one {x p : ℂ} {h : ℝ} (inside : ‖x-p‖ ≤ h) :
    ‖1-x‖ ≤ h+‖1-p‖ ∧ ‖1+x‖ ≤ h+‖1+p‖ := by
  constructor
  · have hx := triangle 1 p x
    rw [norm_sub_rev p x] at hx
    linarith only [hx,inside]
  · have hx := norm_add_le (x-p) (1+p)
    rw [show x-p+(1+p)=1+x by ring] at hx
    linarith only [hx,inside]

theorem correction {x X m q M Q : ℂ} {H em eq : ℝ}
    (inside : ‖x-X‖ ≤ H) (mass : ‖m-M‖ ≤ em) (compliance : ‖q-Q‖ ≤ eq) :
    ‖(m-M)*(1-x)/2‖ ≤ em*(‖1-X‖+H)/2 ∧
    ‖(q-Q)*(1+x)/2‖ ≤ eq*(‖1+X‖+H)/2 := by
  obtain ⟨minus,plus⟩ := near_one inside
  rw [add_comm H] at minus plus
  constructor
  · rw [norm_div,norm_mul,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul mass minus (norm_nonneg _)
      ((norm_nonneg _).trans mass)) (by norm_num)
  · rw [norm_div,norm_mul,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul compliance plus (norm_nonneg _)
      ((norm_nonneg _).trans compliance)) (by norm_num)

theorem pair_perturbation {N D u v y : ℂ} {d0 U V h : ℝ}
    (reference : ‖N/D-y‖ ≤ h) (den : d0 ≤ ‖D‖)
    (mass : ‖u‖ ≤ U) (compliance : ‖v‖ ≤ V) (gap : U+V < d0) :
    D+u+v ≠ 0 ∧
    ‖(N+u-v)/(D+u+v)-y‖ ≤
      h + ((h+‖1-y‖)*U + (h+‖1+y‖)*V)/(d0-U-V) := by
  have hu := (norm_nonneg _).trans mass
  have hv := (norm_nonneg _).trans compliance
  have hp : 0 < d0-U-V := by linarith only [gap]
  have hp0 : 0 < ‖D‖ := by linarith only [hu,hv,gap,den]
  have h0 := norm_pos_iff.mp hp0
  have tri' := norm_sub_norm_le D (D+u+v)
  rw [norm_sub_rev D (D+u+v), show D+u+v-D=u+v by ring] at tri'
  have low : d0-U-V ≤ ‖D+u+v‖ := by
    linarith only [tri',den,norm_add_le u v,mass,compliance]
  have nz := norm_pos_iff.mp (hp.trans_le low)
  refine ⟨nz,?_⟩
  have hres : N+u-v-(D+u+v)*(N/D) = (1-N/D)*u - (1+N/D)*v := by
    have eqn : D*(N/D) = N := by rw [mul_comm,div_mul_cancel₀ _ h0]
    calc
      _ = (1-N/D)*u - (1+N/D)*v + (N-D*(N/D)) := by ring
      _ = _ := by rw [eqn,sub_self,add_zero]
  have first : ‖(1-N/D)*u‖ ≤ (h+‖1-y‖)*U := by
    rw [norm_mul]
    exact mul_le_mul (near_one reference).1 mass (norm_nonneg _) ((norm_nonneg _).trans
      (near_one reference).1)
  have second : ‖(1+N/D)*v‖ ≤ (h+‖1+y‖)*V := by
    rw [norm_mul]
    exact mul_le_mul (near_one reference).2 compliance (norm_nonneg _) ((norm_nonneg _).trans
      (near_one reference).2)
  have err := (norm_sub_le _ _).trans (add_le_add first second)
  rw [add_comm h ((_ + _) / _)]
  apply (triangle _ (N/D) _).trans
  refine add_le_add ?_ reference
  rw [div_sub' nz,hres,norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans err) err hp low

noncomputable def acoustic (m q : ℂ) : Layer :=
  ⟨1-(m+q)/2,(m-q)/2,-((m-q)/2),1+(m+q)/2⟩

theorem acoustic_formula (m q x : ℂ) :
    (acoustic m q).a*x + (acoustic m q).b = x + m*(1-x)/2 - q*(1+x)/2 ∧
    (acoustic m q).c*x + (acoustic m q).d = 1 + m*(1-x)/2 + q*(1+x)/2 := by
  unfold acoustic
  constructor <;> dsimp <;> ring

end Wave

namespace Wave

theorem nominal_floor {C D X x : ℂ} {H : ℝ} (inside : ‖x-X‖ ≤ H) :
    ‖C*X + D‖ - ‖C‖*H ≤ ‖C*x + D‖ := by
  have h := norm_sub_norm_le (C*X+D) (C*x+D)
  rw [norm_sub_rev,add_sub_add_right_eq_sub,← mul_sub,norm_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left inside (norm_nonneg C)]

theorem acoustic_layer {M Q m q X y : ℂ} {H h em eq d0 U V : ℝ}
    (nominal : Valid (acoustic M Q) ⟨X,H⟩ ⟨y,h⟩)
    (mass : ‖m-M‖ ≤ em) (compliance : ‖q-Q‖ ≤ eq)
    (uTop : em*(‖1-X‖+H)/2 ≤ U) (vTop : eq*(‖1+X‖+H)/2 ≤ V)
    (floor : d0 ≤ ‖(acoustic M Q).c*X + (acoustic M Q).d‖ - ‖(acoustic M Q).c‖*H)
    (gap : U+V < d0) :
    Valid (acoustic m q) ⟨X,H⟩
      ⟨y,h+((h+‖1-y‖)*U+(h+‖1+y‖)*V)/(d0-U-V)⟩ := by
  intro x inside
  let N := (acoustic M Q).a*x + (acoustic M Q).b
  let D := (acoustic M Q).c*x + (acoustic M Q).d
  have ref : ‖N/D-y‖ ≤ h := (nominal x inside).2
  have hx : ‖x-X‖ ≤ H := inside
  have low : d0 ≤ ‖D‖ := floor.trans (nominal_floor hx)
  obtain ⟨um,vq⟩ := correction hx mass compliance
  have p := pair_perturbation ref low (um.trans uTop) (vq.trans vTop) gap
  have n : (acoustic m q).a*x + (acoustic m q).b =
      N + (m-M)*(1-x)/2 - (q-Q)*(1+x)/2 := by
    unfold N
    rw [(acoustic_formula m q x).1, (acoustic_formula M Q x).1]
    ring
  have d : (acoustic m q).c*x + (acoustic m q).d =
      D + (m-M)*(1-x)/2 + (q-Q)*(1+x)/2 := by
    unfold D
    rw [(acoustic_formula m q x).2, (acoustic_formula M Q x).2]
    ring
  unfold Layer.apply
  rw [n,d]
  exact p

end Wave

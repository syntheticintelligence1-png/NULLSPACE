import DCT
noncomputable section
namespace Blind
open Real Finset
theorem dc_diff (m : ℕ) : ∀ p ∈ range m, ∀ j < m,
    |dc m p (j+1) - dc m p j| ≤ tmode m p := by
  intro p hp j _
  let a := theta m p*((j:ℝ)+1)
  have h : dc m p (j+1) - dc m p j = -sin a * tmode m p := by
    unfold dc tmode
    push_cast
    rw [show theta m p*((j:ℝ)+1+1/2)=a+theta m p/2 by unfold a;ring,
        show theta m p*((j:ℝ)+1/2)=a-theta m p/2 by unfold a;ring,
        cos_add,cos_sub];ring
  rw [h,abs_mul,abs_neg,abs_of_nonneg (tmode_bound m p hp).1]
  exact mul_le_of_le_one_left (tmode_bound m p hp).1 (abs_sin_le_one a)
#print axioms dc_diff
end Blind

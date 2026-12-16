import Image
namespace Wave

theorem perturb_output {g G q Q w : ℂ} {eg eq m r : ℝ} (positive : 0 < m)
    (den : m ≤ ‖q‖) (reference : G = Q*w)
    (top : ‖g-G‖ ≤ eg) (bottom : ‖q-Q‖ ≤ eq)
    (correction : eg + eq * ‖w‖ ≤ r*m) (hr : 0 ≤ r) :
    ‖g/q-w‖ ≤ r := by
  have pos := positive.trans_le den
  rw [div_sub' (norm_pos_iff.mp pos),norm_div,div_le_iff₀ pos]
  have iden : g-q*w = (g-G) - (q-Q)*w := by rw [reference]; ring
  rw [iden]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add top (mul_le_mul_of_nonneg_right bottom (norm_nonneg _))).trans
    (correction.trans (mul_le_mul_of_nonneg_left den hr))

theorem perturb_affine {a b A B x p : ℂ} {ea eb h : ℝ}
    (inside : ‖x-p‖ ≤ h) (ha : ‖a-A‖ ≤ ea) (hb : ‖b-B‖ ≤ eb) :
    ‖(a*x+b)-(A*x+B)‖ ≤ ea*(‖p‖+h) + eb := by
  rw [show (a*x+b)-(A*x+B) = (a-A)*x+(b-B) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  rw [norm_mul]
  exact mul_le_mul ha (magnitude inside) (norm_nonneg _) ((norm_nonneg _).trans ha)

/-- Enlarge a valid reference image by a coefficient perturbation budget. -/
theorem stable_image {a b c d A B C D p y : ℂ} {h r ea eb ec ed m δ : ℝ}
    (reference : Valid ⟨A,B,C,D⟩ ⟨p,h⟩ ⟨y,r⟩)
    (ha : ‖a-A‖ ≤ ea) (hb : ‖b-B‖ ≤ eb) (hc : ‖c-C‖ ≤ ec) (hd : ‖d-D‖ ≤ ed)
    (positive : 0 < m) (slack : 0 ≤ δ)
    (low : m ≤ ‖C*p+D‖ - ‖C‖*h - ec*(‖p‖+h) - ed)
    (budget : ea*(‖p‖+h) + eb + (ec*(‖p‖+h)+ed)*(‖y‖+r) ≤ δ*m) :
    Valid ⟨a,b,c,d⟩ ⟨p,h⟩ ⟨y,r+δ⟩ := by
  intro x inside
  have H : ‖x-p‖ ≤ h := inside
  have lower := denom_lower H hc hd low
  have Q : C*x+D ≠ 0 := (reference x inside).1
  let w := (A*x+B)/(C*x+D)
  have point : ‖w-y‖ ≤ r := (reference x inside).2
  have bottom := perturb_affine H hc hd
  have top := perturb_affine H ha hb
  have cord := add_le_add (le_refl (ea*(‖p‖+h)+eb))
    (mul_le_mul_of_nonneg_left (magnitude point) ((norm_nonneg _).trans bottom))
  have ident : A*x+B = (C*x+D)*w := by unfold w; rw [mul_comm (C*x+D),div_mul_cancel₀ _ Q]
  have delta := perturb_output positive lower ident top bottom (cord.trans budget) slack
  refine ⟨norm_pos_iff.mp (positive.trans_le lower),?_⟩
  exact (triangle _ w _).trans ((add_le_add delta point).trans (le_of_eq (add_comm ..)))

/-- Recenter a disk using a separately bounded rounding error. -/
theorem recenter {f : Layer} {s t u : Disk}
    (valid : Valid f s t) (rounding : t.radius + ‖t.center-u.center‖ ≤ u.radius) :
    Valid f s u := by
  intro x hx
  obtain ⟨nz,h⟩ := valid x hx
  exact ⟨nz,(triangle _ t.center _).trans ((add_le_add h le_rfl).trans rounding)⟩

structure Stage where
  layer : Layer
  target : Disk

def Checked : Disk → List Stage → Prop
  | _, [] => True
  | s, k :: ks => Valid k.layer s k.target ∧ Checked k.target ks

noncomputable def propagate (x : ℂ) (ks : List Stage) : ℂ :=
  ks.foldl (fun u k => k.layer.apply u) x

def destination (s : Disk) (ks : List Stage) : Disk :=
  ks.foldl (fun _ k => k.target) s

def Defined : ℂ → List Stage → Prop
  | _, [] => True
  | x, k :: ks => k.layer.c*x + k.layer.d ≠ 0 ∧ Defined (k.layer.apply x) ks

theorem fold_safe {s : Disk} {x : ℂ} (ks : List Stage)
    (cert : Checked s ks) (inside : s.has x) :
    Defined x ks ∧ (destination s ks).has (propagate x ks) := by
  induction ks generalizing s x with
  | nil => exact ⟨trivial,inside⟩
  | cons k ks ih =>
    obtain ⟨nz,h⟩ := cert.1 x inside
    obtain ⟨defi,final⟩ := ih cert.2 h
    exact ⟨⟨nz,defi⟩,final⟩

theorem append_safe {s : Disk} (xs ys : List Stage)
    (first : Checked s xs) (second : Checked (destination s xs) ys) :
    Checked s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact second
  | cons k ks ih => exact ⟨first.1, ih first.2 second⟩

end Wave

import Drift

/-!
# Two drives with arbitrary contact resistances

The same contact resistance field is used in the two experiments.
Each drive may have its own arbitrary additive voltage reference.
Only the four corners are both driven and sensed in a given experiment.
-/
noncomputable section
namespace Grid.Contact
open Grid Finset
set_option maxHeartbeats 1700000
variable {m : ℕ}

def X : Field := fun i _ => i
def Y : Field := fun _ j => j
def tr (v : Field) : Field := fun i j => v j i

theorem driveX (m : ℕ) (v : Field) :
    E m X v = ∑ i ∈ range (m+1), (v m i - v 0 i) := by
  have h (i k : ℕ) : X (i+1) k - X i k = 1 := by simp [X]
  have h' (i k : ℕ) : X i (k+1) - X i k = 0 := by simp [X]
  simp only [E,line,h,h',one_mul,zero_mul,sum_const_zero,add_zero,sum_range_sub]
  exact sum_congr rfl (fun i _ => sum_range_sub (fun j => v j i) m)

theorem driveY (m : ℕ) (v : Field) :
    E m Y v = ∑ i ∈ range (m+1), (v i m - v i 0) := by
  have h (i k : ℕ) : Y (i+1) k - Y i k = 0 := by simp [Y]
  have h' (i k : ℕ) : Y i (k+1) - Y i k = 1 := by simp [Y]
  simp only [E,line,h,h',one_mul,zero_mul,sum_const_zero,zero_add,sum_range_sub]

def rows (m : ℕ) (f : ℕ → ℝ) (k : ℝ) (v : Field) :=
  ∑ i ∈ range (m+1), f i * (v i m + k * v i 0)

def current (m i : ℕ) : ℝ := (if i = m then 1 else 0) - (if i = 0 then 1 else 0)

def rawX (m : ℕ) (r : Field) (a : ℝ) (u : Field) : Field :=
  fun i j => u i j + a + current m i * r i j
def rawY (m : ℕ) (r : Field) (b : ℝ) (v : Field) : Field :=
  fun i j => v i j + b + current m j * r i j

structure Weights (m : ℕ) (f g h : ℕ → ℝ) : Prop where
  f0 : f 0 = 1
  fm : f m = -1
  g0 : g 0 = 1
  gm : g m = -1
  h0 : h 0 = 1
  hm : h m = 1
  fs : ∑ i ∈ range (m+1), f i = 0
  hs : ∑ i ∈ range (m+1), h i = 0
  moment : ∑ i ∈ range (m+1), (i:ℝ)*h i = 0

def triple (m : ℕ) (f g h : ℕ → ℝ) (u v : Field) : ℝ × ℝ × ℝ :=
  (rows m f 1 u - rows m f 1 (tr v),
   rows m g (-1) u + rows m h 1 (tr v),
   rows m h 1 u + rows m g (-1) (tr v))

lemma raw_rows (m : ℕ) (f : ℕ → ℝ) (r u : Field) (k a : ℝ) :
    rows m f k (rawX m r a u) = rows m f k u +
      (∑ i ∈ range (m+1), f i)*(a+k*a) +
      (f m*(r m m+k*r m 0) - f 0*(r 0 m+k*r 0 0)) := by
  have hd (i : ℕ) :
      f i * (rawX m r a u i m + k * rawX m r a u i 0) =
        f i * (u i m + k * u i 0) + f i * (a+k*a) +
        ((if i = m then f i*(r i m+k*r i 0) else 0) -
         (if i = 0 then f i*(r i m+k*r i 0) else 0)) := by
    unfold rawX current
    split_ifs <;> ring
  simp [rows,hd,sum_add_distrib,sum_sub_distrib,sum_mul]

variable {f g h : ℕ → ℝ}

/-- The same cancellation holds even for two arbitrary internal voltage
fields. No symmetry is imposed on the contact resistances. -/
theorem contact_reject (H : Weights m f g h) (r u v : Field) (a b : ℝ) :
    triple m f g h (rawX m r a u) (rawY m r b v) = triple m f g h u v := by
  rw [triple,triple,show tr (rawY m r b v) = rawX m (tr r) b (tr v) by rfl]
  simp only [raw_rows,H.fs,H.hs,H.f0,H.fm,H.g0,H.gm,H.h0,H.hm,Prod.mk.injEq]
  simp only [tr]
  constructor
  · ring
  constructor <;> ring

lemma baseline (H : Weights m f g h) (c : ℝ) :
    triple m f g h (Offset.scaled c⁻¹ X) (Offset.scaled c⁻¹ Y) = (0,0,0) := by
  have h1 : rows m h 1 (Offset.scaled c⁻¹ X) = 0 := by
    calc
      _ = (2*c⁻¹) * (∑ i ∈ range (m+1), (i:ℝ)*h i) := by
        rw [rows,mul_sum]
        exact sum_congr rfl (fun _ _ => by simp only [Offset.scaled,X]; ring)
      _ = _ := by rw [H.moment,mul_zero]
  have h2 : rows m g (-1) (Offset.scaled c⁻¹ X) = 0 := by
    simp [rows,Offset.scaled,X]
  rw [triple,show tr (Offset.scaled c⁻¹ Y) = Offset.scaled c⁻¹ X by rfl,
    h1,h2,sub_self,add_zero]

theorem cancel (H : Weights m f g h) (r : Field) (a b c : ℝ) :
    triple m f g h (rawX m r a (Offset.scaled c⁻¹ X))
      (rawY m r b (Offset.scaled c⁻¹ Y)) = (0,0,0) :=
  (contact_reject H _ _ _ _ _).trans (baseline H c)


/-- Arbitrary positive common conductance c and fractional loss d. -/
def Driven (m : ℕ) (e : Edge) (d c : ℝ) (u w : Field) :=
  ∀ v : Field, c*(E m w v - d*drop e w*drop e v) = E m u v

theorem solve (hm : 0 < m) {e : Edge} (he : Good m e) {d c : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 < c) (u : Field) :
    ∃ w, Driven m e d c u w := by
  obtain ⟨w,hw⟩ := grid_repair hm he hd hd' u
  refine ⟨Offset.scaled c⁻¹ w, ?_⟩
  intro v
  rw [symmE m _ v,Offset.scaleEnergy,symmE m v w,Offset.scaleDrop, ← hw v]
  field_simp

theorem decompose {e : Edge} {p u w : Field} {d c : ℝ}
    (hc : 0 < c) (hp : ∀ v, E m p v = drop e v) (hn : 1 - d*drop e p ≠ 0)
    (hw : Driven m e d c u w) :
    ∃ b : ℝ, ∀ i ≤ m, ∀ j ≤ m, w i j =
      c⁻¹*u i j + (d/(1-d*drop e p)/c * drop e u)*p i j + b := by
  let q := d/(1-d*drop e p)/c * drop e u
  let z : Field := fun i j => w i j - (c⁻¹*u i j + q*p i j + 0)
  have hws : Responds m e d u (Offset.scaled c w) := by
    intro v
    rw [symmE m _ v,Offset.scaleEnergy,symmE m v w,Offset.scaleDrop, ← hw v]
    ring
  have hz (v : Field) : E m v z = 0 := by
    have h := grid_readout hp hn hws v
    rw [Offset.scaleEnergy] at h
    unfold z
    rw [subE,affineE,symmE m v p,hp]
    apply mul_left_cancel₀ hc.ne'
    unfold q
    rw [mul_zero]
    calc
      _ = c*E m v w - E m v u - d/(1-d*drop e p) * drop e u * drop e v := by
        field_simp
        ring
      _ = 0 := by rw [h,sub_self]
  have hflat (a : Wire m) : MeshEnergy.drop (mesh m) a (sample m z) = 0 := by
    obtain ⟨r,hr⟩ := MeshEnergy.exists_edge (mesh m) a
    rw [← hr, ← sample_extend r, energy_sample, hz]
  refine ⟨z 0 0, ?_⟩
  intro i hi j hj
  have hx := flat_grid (sample m z) hflat
    (⟨i,by omega⟩,⟨j,by omega⟩)
  change w i j - (c⁻¹ * u i j + q*p i j + 0) = z 0 0 at hx
  change w i j = c⁻¹*u i j + q*p i j + z 0 0
  linarith only [hx]

lemma row_linear {a b c k : ℝ} {u v w : Field}
    (hw : ∀ i ≤ m, ∀ j ≤ m, w i j = c⁻¹*u i j + a*v i j + b)
    (f : ℕ → ℝ) (hf : (∑ i ∈ range (m+1), f i) = 0 ∨ k = -1) :
    rows m f k w = rows m f k (Offset.scaled c⁻¹ u) + a*rows m f k v := by
  have hz : (∑ i ∈ range (m+1), f i)*(b+k*b) = 0 := by
    rcases hf with hf|hf <;> rw [hf] <;> ring
  rw [← add_zero (rows m f k (Offset.scaled c⁻¹ u) + _),← hz]
  simp only [rows,Offset.scaled,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [hw i h m le_rfl, hw i h 0 (by omega)]
  ring

/-- Exact response, expressed directly in terms of the edge dipole p.
The contact field is completely arbitrary but shared by the two drives.
No mode expansion or additional harmonicity assumptions are needed. -/
theorem contact_signals (hm : 0 < m) (H : Weights m f g h)
    {e : Edge} (he : Good m e) {d c : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hc : 0 < c) {u v : Field} (hu : Driven m e d c X u) (hv : Driven m e d c Y v)
    (r : Field) (a b : ℝ) :
    ∃ (p : Field) (q : ℝ), (∀ z, E m p z = drop e z) ∧
      q = d/(1-d*drop e p)/c ∧ d/c ≤ q ∧ q ≤ 4*d/c ∧
      triple m f g h (rawX m r a u) (rawY m r b v) =
      (q*(drop e X * rows m f 1 p - drop e Y * rows m f 1 (tr p)),
       q*(drop e X * rows m g (-1) p + drop e Y * rows m h 1 (tr p)),
       q*(drop e X * rows m h 1 p + drop e Y * rows m g (-1) (tr p))) := by
  obtain ⟨p,hp,_,_,hlo,hl,hr⟩ := grid_dipole hm he hd hd'
  have hn : 1 - d*drop e p ≠ 0 := by linarith
  let q := d/(1-d*drop e p)/c
  refine ⟨p,q,hp,rfl,div_le_div_of_nonneg_right hl hc.le,
    div_le_div_of_nonneg_right hr hc.le,?_⟩
  obtain ⟨A,hA⟩ := decompose hc hp hn hu
  obtain ⟨B,hB⟩ := decompose hc hp hn hv
  have hT (i) (hi : i ≤ m) (j) (hj : j ≤ m) :
      tr v i j = c⁻¹*X i j + (q * drop e Y)*tr p i j + B := hB j hj i hi
  rw [contact_reject H,triple,row_linear hA f (.inl H.fs),row_linear hT f (.inl H.fs),
    row_linear hA g (.inr rfl),row_linear hT h (.inl H.hs),
    row_linear hA h (.inl H.hs),row_linear hT g (.inr rfl)]
  have hb := baseline H c
  rw [triple,show tr (Offset.scaled c⁻¹ Y) = Offset.scaled c⁻¹ X by rfl,
    Prod.mk.injEq,Prod.mk.injEq] at hb
  simp only [Prod.mk.injEq,q]
  exact ⟨by ring,by linarith only [hb.2.1],by linarith only [hb.2.2]⟩

#print axioms contact_reject
#print axioms cancel
#print axioms solve
#print axioms contact_signals
end Grid.Contact

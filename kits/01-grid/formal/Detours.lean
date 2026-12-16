import Bridge
import Blind

/-!
# Resistance on the blind pair and the physical consequence

The two disjoint detours beside an inward edge give the resistance
bound 3/5 directly from the grid energy. The final theorem connects
these resistance bounds and the actual circuit equations to the sparse
estimate, conditional only on the finite spectral representation.
-/
noncomputable section
namespace Grid
open Finset Edge
variable {m : ℕ}
set_option maxHeartbeats 1600000

private theorem two_le {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    f i + f j ≤ ∑ k ∈ range m, f k := by
  have h : ({i,j} : Finset ℕ) ⊆ range m := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rw [mem_range]
    omega
  have h' := sum_le_sum_of_subset_of_nonneg (f:=f) h (fun k _ _ => hf k)
  simpa only [sum_insert (show i ∉ ({j} : Finset ℕ) by simp [hne]),sum_singleton] using h'

private theorem three_le {i : ℕ} (hi : i+2 < m)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    f i + (f (i+1) + f (i+2)) ≤ ∑ k ∈ range m, f k := by
  have h : ({i,i+1,i+2} : Finset ℕ) ⊆ range m := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rw [mem_range]
    omega
  have h' := sum_le_sum_of_subset_of_nonneg (f:=f) h (fun k _ _ => hf k)
  simpa using h'

private theorem line_nn (m : ℕ) (u : ℕ → ℝ) : 0 ≤ line m u u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

private theorem line_pair {i : ℕ} (hi : i+1 < m) (u : ℕ → ℝ) :
    (u (i+1) - u i)^2 + (u (i+2) - u (i+1))^2 ≤ line m u u := by
  simp only [pow_two,line]
  exact two_le (i:=i) (f:=fun j => (u (j+1) - u j) * (u (j+1) - u j)) (by omega) hi (by omega) (fun _ => mul_self_nonneg _)

private theorem line_first (hm : 0 < m) (u : ℕ → ℝ) :
    (u 1 - u 0)^2 ≤ line m u u := by
  simp only [pow_two,line]
  exact single_le_sum (f:=fun j => (u (j+1) - u j) * (u (j+1) - u j)) (fun _ _ => mul_self_nonneg _) (mem_range.mpr hm)

/-- Each of the two neighboring squares supplies an independent detour. -/
theorem horizontal_detours {x : ℕ} (hx : 0 < x) (hx' : x < m) (u : Field) :
    5 * (drop (.Vt x 0) u)^2 ≤ 3 * E m u u := by
  cases x with
  | zero => omega
  | succ i =>
    have h1 := two_le (m:=m+1) (i:=0) (j:=1) (by omega) (by omega) (by omega)
      (fun j => line_nn m (fun x => u x j))
    have h2 := three_le (m:=m+1) (i:=i) (by omega) (fun j => line_nn m (u j))
    have h3 := line_pair hx' (fun x => u x 0)
    have h4 := line_pair hx' (fun x => u x 1)
    have h5 := line_first (by omega : 0 < m) (u i)
    have h6 := line_first (by omega : 0 < m) (u (i+1))
    have h7 := line_first (by omega : 0 < m) (u (i+2))
    have cs (t s a b : ℝ) :
        (t-s)^2 ≤ 3*((t-a)^2 + (a-b)^2 + (b-s)^2) := by
      linarith only [sq_nonneg (t-a-(a-b)), sq_nonneg (a-b-(b-s)), sq_nonneg (t-a-(b-s))]
    have hl := cs (u (i+1) 1) (u (i+1) 0) (u i 1) (u i 0)
    have hr := cs (u (i+1) 1) (u (i+1) 0) (u (i+2) 1) (u (i+2) 0)
    simp only [drop,E,Nat.succ_eq_add_one]
    linarith only [h1,h2,h3,h4,h5,h6,h7,hl,hr]

theorem middle_resistance {x : ℕ} (hx : 0 < x) (hx' : x < m)
    {u : Field} (hu : ∀ v, E m u v = drop (.Vt x 0) v) :
    drop (.Vt x 0) u ≤ 3/5 := by
  have h := horizontal_detours hx hx' u
  rw [hu] at h
  nlinarith

/-- A fixed simultaneous choice of all intact single-edge responses.
Values at inadmissible edges do not enter the physical conclusions. -/
def Dipoles (m : ℕ) (p : Edge → Field) :=
  ∀ e, Good m e → ∀ v, E m (p e) v = drop e v

theorem dipoles_exist (hm : 0 < m) : ∃ p : Edge → Field, Dipoles m p := by
  classical
  have hex (e : Edge) : ∃ u : Field, Good m e → ∀ v, E m u v = drop e v := by
    by_cases h : Good m e
    · obtain ⟨p,hp,_⟩ := grid_dipole hm h (d:=1) (by norm_num) le_rfl
      exact ⟨p,fun _ => hp⟩
    · exact ⟨U,fun h' => (h h').elim⟩
  exact ⟨fun e => (hex e).choose,fun e => (hex e).choose_spec⟩

def resistance (p : Edge → Field) (e : Edge) := drop e (p e)

theorem all_resistances (hm : 0 < m) {p : Edge → Field} (hp : Dipoles m p)
    {e : Edge} (he : Good m e) : 0 ≤ resistance p e ∧ resistance p e ≤ 3/4 := by
  obtain ⟨z,hz,hl,hr,_⟩ := grid_dipole hm he (d:=1) (by norm_num) le_rfl
  rw [resistance, ← hz (p e),symmE, hp _ he]
  exact ⟨hl,hr⟩

/-- For every test there are physical damaged states for both scenarios,
and all choices of those states give close powers. -/
def IndistinguishableBelow {L : Type*} (m : ℕ) (u : L → Field)
    (e f : Edge) (d d' z : ℝ) : Prop :=
  ∀ j, (∃ w w', Responds m e d (u j) w ∧ Responds m f d' (u j) w') ∧
    (∀ w w', Responds m e d (u j) w → Responds m f d' (u j) w' →
      |E m (u j) w - E m (u j) w'| < z)

theorem close_powers {L : Type*} (hm : 0 < m) {p : Edge → Field}
    (hp : Dipoles m p) {u : L → Field}
    {e f : Edge} {d d' z : ℝ} (he : Good m e) (hf : Good m f)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hf0 : 0 ≤ d') (hf1 : d' ≤ 1)
    (h : ∀ j, |Blind.power (resistance p e) d (drop e (u j)) -
               Blind.power (resistance p f) d' (drop f (u j))| < z) :
    IndistinguishableBelow m u e f d d' z := by
  have hn (a : Edge) (ha : Good m a) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
      1 - c*drop a (p a) ≠ 0 := by
    have hhi := (all_resistances hm hp ha).2
    unfold resistance at hhi
    nlinarith
  intro j
  constructor
  · obtain ⟨w,hw⟩ := grid_repair hm he hd hd' (u j)
    obtain ⟨w',hw'⟩ := grid_repair hm hf hf0 hf1 (u j)
    exact ⟨w,w',hw,hw'⟩
  · intro w w' hw hw'
    rw [show E m (u j) w - E m (u j) w' =
      (E m (u j) w - E m (u j) (u j)) - (E m (u j) w' - E m (u j) (u j)) by ring,
      grid_readout (hp _ he) (hn e he d hd hd') hw,
      grid_readout (hp _ hf) (hn f hf d' hf0 hf1) hw']
    simpa only [Blind.power, resistance, pow_two, mul_assoc] using h j

open Blind in
/-- End-to-end conditional result. The remaining spectral input is stated
mode by mode in Blind.Modes and Blind.Representation. The analytic proof
connecting a contact-free strip to that input is in the paper. -/
theorem sparse_physical {k : ℕ} {L : Type*} (S : Finset ℕ) (hs : S.card ≤ 2*k)
    (hd : 0 < radius m k) (u : L → Field)
    {p : Edge → Field} (hp : Dipoles m p)
    (hmodes : ∀ x, radius m k ≤ x → x+1+radius m k ≤ m →
      (∀ s ∈ S, s+radius m k ≤ x ∨ x+1+radius m k ≤ s) →
      ∀ j, Representation x (resistance p) (fun e => drop e (u j)) (radius m k)) :
    ∃ e f g : Edge, Good m e ∧ Good m f ∧ Good m g ∧ e ≠ f ∧ e ≠ g ∧
      IndistinguishableBelow m u e f 1 1 (800/(radius m k:ℝ)^5) ∧
      (∃ d d' : ℝ, 1/10 ≤ d ∧ d ≤ 1 ∧ 1/10 ≤ d' ∧ d' ≤ 1 ∧
        IndistinguishableBelow m u e g d d' (610/(radius m k:ℝ)^6)) := by
  have hm : 0 < m := by
    by_contra hx
    have ht : m = 0 := by omega
    simp [ht,radius] at hd
  have hr (e : Edge) (he : Good m e) : 0 ≤ resistance p e ∧ resistance p e ≤ 1 := by
    obtain ⟨hl,hu⟩ := all_resistances hm hp he
    exact ⟨hl,by linarith⟩
  have hmid (i : ℕ) (hi : 0 < i) (hi' : i < m) : resistance p (.Vt i 0) ≤ 3/5 :=
    middle_resistance hi hi' (hp _ ⟨hi'.le,hm⟩)
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfull,d,d',h1,h2,h3,h4,hpart⟩ :=
    sparse S hs hd (resistance p) (fun j e => drop e (u j)) hr hmid hmodes
  exact ⟨e,f,g,he,hf,hg,hef,heg,
    close_powers hm hp he hf (by norm_num) le_rfl (by norm_num) le_rfl hfull,
    d,d',h1,h2,h3,h4, close_powers hm hp he hg (by linarith) h2 (by linarith) h4 hpart⟩

#print axioms middle_resistance
#print axioms dipoles_exist
#print axioms sparse_physical
end Grid

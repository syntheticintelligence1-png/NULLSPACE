import Receiver
namespace Industrial

/-- Receiver composition for asymmetric readout. Resistance in the
chosen engineering units. β is the ticks-per-unit gain. -/
structure Measured (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  site : Site
  band : Band
  w : Trial E
  t : Trial E
  L : ℝ
  U : ℝ
  T : ℝ
  V : ℂ
  Z : ℂ
  g : ℂ
  r : ℝ
  M : ℝ
  α : ℝ
  β : ℝ
  fixed : ℝ
  noise : ℝ
  analog : ℝ
  listed : band ∈ site.bands
  wj : w.jq = w.ji
  wv : w.vq = w.vi
  wd : ‖w.ji - w.vi‖^2 ≤ U-L
  tj : t.jq = t.ji
  tv : t.vq = t.vi
  td : ‖t.ji - t.vi‖^2 ≤ T
  response : V = w.V - t.V
  common : w.L = ↑L
  opposite : t.L = 0
  nonneg : 0 ≤ L-T
  gain : ‖g-1‖ ≤ α
  supply : 0 < r
  passive : 0 ≤ Z.re
  bound : ‖Z‖ ≤ M
  small : M ≤ r
  scale : 0 < β
  budget : |analog - β * ((r:ℂ)/(↑r + Z) * (g*V)).re| + 1/2 ≤ β*(fixed + noise)
  adc : site.y = round analog
  low : band.lo ≤ ⌈β*((L-T) - ((L-T)+U)/2*(M/(r+M)) - α*U - fixed - noise)⌉
  high : ⌊β*(U + α*U + fixed + noise)⌋ ≤ band.hi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem measured_inside (x : Measured E) : x.band.code ∈ candidates x.site := by
  have f := field_shifted x.w x.t x.wj x.wv x.wd x.tj x.tv x.td
    x.response x.common x.opposite
  have load := passive_load x.supply x.passive x.bound x.small
  have pair := load_envelope f x.nonneg x.gain load.1 load.2
    (add_pos_of_pos_of_nonneg x.supply ((norm_nonneg _).trans x.bound))
  have tick : |(x.site.y:ℝ)-x.analog| ≤ 1/2 := by
    rw [x.adc,abs_sub_comm]
    exact abs_sub_round _
  have hw := (abs_le.mp ((abs_sub_le (x.site.y:ℝ) x.analog
    (x.β * ((x.r:ℂ)/(↑x.r + x.Z) * (x.g*x.V)).re)).trans
    ((add_le_add tick le_rfl).trans ((le_of_eq (add_comm ..)).trans x.budget))))
  apply (member_iff ..).mpr
  refine ⟨x.band,x.listed,tick_cover ?_ ?_ x.low x.high,rfl⟩
  · linarith only [mul_le_mul_of_nonneg_left pair.1 x.scale.le,hw.1]
  · linarith only [mul_le_mul_of_nonneg_left pair.2 x.scale.le,hw.2]

theorem measured_match (hs : List (Measured E)) :
    matchesAll (hs.map Measured.site) (hs.map (fun h => h.band.code)) := by
  induction hs with
  | nil => trivial
  | cons h hs ih => exact ⟨measured_inside h,ih⟩

theorem measured_sound (hs : List (Measured E)) {cap : Nat} {guardOK : Bool} {reported : List Nat}
    (count : faults (hs.map (fun h => h.band.code)) ≤ cap)
    (verdict : classify guardOK (hs.map Measured.site) cap = .report reported) :
    reported = hs.map (fun h => h.band.code) :=
  sound ⟨measured_match hs,count⟩ verdict

theorem measured_unique (hs : List (Measured E)) {cap : Nat}
    (count : faults (hs.map (fun h => h.band.code)) ≤ cap)
    (sep : ∀ s ∈ hs.map Measured.site, ∀ j ∈ candidates s, ∀ k ∈ candidates s, j = k) :
    classify true (hs.map Measured.site) cap = .report (hs.map (fun h => h.band.code)) :=
  separated ⟨measured_match hs,count⟩ sep

theorem measured_excess (hs : List (Measured E)) {cap : Nat}
    (over : cap < faults (hs.map (fun h => h.band.code)))
    (sep : ∀ s ∈ hs.map Measured.site, ∀ j ∈ candidates s, ∀ k ∈ candidates s, j = k) :
    classify true (hs.map Measured.site) cap = .outside :=
  excess (measured_match hs) over sep

end Industrial

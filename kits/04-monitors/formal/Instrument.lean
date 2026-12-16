import Polarization
import Completeness

namespace Industrial

theorem compliance {gain Z : ℂ} {α Zmax limit : ℝ}
    (meter : ‖gain-1‖ ≤ α) (drive : ‖Z‖ ≤ Zmax)
    (room : (1+α)*Zmax ≤ limit) : ‖gain*Z‖ ≤ limit := by
  have h := norm_sub_norm_le gain 1
  rw [norm_one] at h
  rw [norm_mul]
  have h1 : ‖gain‖ ≤ 1 + α := by linarith only [meter,h]
  exact (mul_le_mul h1 drive (norm_nonneg _) ((norm_nonneg _).trans h1)).trans room

/-- For a finite loading equation z = x + f with feedback norm ≤ θ‖x‖.
The same estimate works in a normed multiport space. -/
theorem loading {E : Type*} [NormedAddCommGroup E] {x f z : E} {θ : ℝ}
    (eqn : z = x + f) (feedback : ‖f‖ ≤ θ * ‖x‖) (h : 0 ≤ θ) (small : θ < 1) :
    ‖x-z‖ ≤ θ * ‖z‖ / (1-θ) := by
  have hn := norm_sub_le z f
  rw [eqn,add_sub_cancel_right,← eqn] at hn
  have h1 : (1-θ) * ‖x‖ ≤ ‖z‖ := by linarith only [hn,feedback]
  have h2 := mul_le_mul_of_nonneg_left h1 h
  have h3 := mul_le_mul_of_nonneg_right feedback (sub_nonneg.mpr small.le)
  rw [le_div_iff₀ (sub_pos.mpr small)]
  have hx : ‖x-z‖ = ‖f‖ := by rw [norm_sub_rev,eqn,add_sub_cancel_left]
  rw [hx]
  linarith only [h2,h3]

theorem triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)

theorem complex_gain {V g : ℂ} {r d α : ℝ}
    (field : ‖V - ↑r‖ ≤ d) (gain : ‖g-1‖ ≤ α) :
    ‖g*V - ↑r‖ ≤ d + α*(|r|+d) := by
  have a := (norm_nonneg _).trans gain
  have bound : ‖V‖ ≤ |r| + d := by
    have n := norm_sub_norm_le V ↑r
    rw [Complex.norm_real,Real.norm_eq_abs] at n
    linarith only [field,n]
  have e : ‖g*V - V‖ ≤ α * (|r|+d) := by
    rw [← sub_one_mul,norm_mul]
    exact mul_le_mul gain bound (norm_nonneg _) a
  exact (triangle _ V _).trans ((add_le_add e field).trans (le_of_eq (add_comm ..)))

/-- Signal units are ADC ticks. The final half tick assumes a nearest
rounding converter whose range has already been checked. -/
noncomputable def error (r d α load switch amp noise : ℝ) : ℝ :=
  d + α*(|r|+d) + load + switch + amp + noise + 1/2

theorem readout {V g x z a m : ℂ} {r d α load switch amp noise : ℝ} {y : ℤ}
    (field : ‖V - ↑r‖ ≤ d) (gain : ‖g-1‖ ≤ α)
    (loadingError : ‖x - g*V‖ ≤ load) (parasitic : ‖z-x‖ ≤ switch)
    (amplifier : ‖a-z‖ ≤ amp) (noiseBound : ‖m-a‖ ≤ noise)
    (adc : y = round m.re) :
    |(y:ℝ)-r| ≤ error r d α load switch amp noise := by
  have h1 := complex_gain field gain
  have h2 := (triangle x (g*V) ↑r).trans (add_le_add loadingError h1)
  have h3 := (triangle z x ↑r).trans (add_le_add parasitic h2)
  have h4 := (triangle a z ↑r).trans (add_le_add amplifier h3)
  have h5 := (triangle m a ↑r).trans (add_le_add noiseBound h4)
  have hm : |m.re-r| ≤ ‖m - ↑r‖ := Complex.abs_re_le_norm (m - ↑r)
  have digit : |(y:ℝ)-m.re| ≤ 1/2 := by
    rw [adc,abs_sub_comm]
    exact abs_sub_round _
  unfold error
  exact (abs_sub_le _ m.re _).trans ((add_le_add digit (hm.trans h5)).trans
    (le_of_eq (by ring)))

theorem outward {y : ℤ} {c r : ℝ} {b : Band}
    (bound : |(y:ℝ) - c| ≤ r) (low : (b.lo:ℝ) ≤ c-r) (high : c+r ≤ (b.hi:ℝ)) :
    b.covers y := by
  have h := abs_le.mp bound
  exact ⟨(Int.cast_le (R := ℝ)).mp (by linarith only [low,h.1]),
    (Int.cast_le (R := ℝ)).mp (by linarith only [high,h.2])⟩

/-- A single site in normalized tick units. D and T modes are the sum
and difference polarizations. All physical conditions are explicit inputs. -/
structure Trace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  site : Site
  band : Band
  w : Trial E
  z : Trial E
  L : ℝ
  U : ℝ
  T : ℝ
  V : ℂ
  g : ℂ
  x : ℂ
  u : ℂ
  a : ℂ
  m : ℂ
  α : ℝ
  load : ℝ
  switch : ℝ
  amp : ℝ
  noise : ℝ
  listed : band ∈ site.bands
  wj : w.jq = w.ji
  wv : w.vq = w.vi
  wd : ‖w.ji - w.vi‖^2 ≤ U-L
  zj : z.jq = z.ji
  zv : z.vq = z.vi
  zd : ‖z.ji - z.vi‖^2 ≤ T
  response : V = w.V - z.V
  common : w.L = ↑L
  opposite : z.L = 0
  gain : ‖g-1‖ ≤ α
  loadingError : ‖x - g*V‖ ≤ load
  parasitic : ‖u-x‖ ≤ switch
  amplifier : ‖a-u‖ ≤ amp
  noiseBound : ‖m-a‖ ≤ noise
  adc : site.y = round m.re
  low : (band.lo:ℝ) ≤ (U+(L-T))/2 - error ((U+(L-T))/2) ((U-(L-T))/2) α load switch amp noise
  high : (U+(L-T))/2 + error ((U+(L-T))/2) ((U-(L-T))/2) α load switch amp noise ≤ (band.hi:ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem trace_inside (h : Trace E) : h.band.code ∈ candidates h.site := by
  have f := field_shifted h.w h.z h.wj h.wv h.wd h.zj h.zv h.zd h.response h.common h.opposite
  have m := readout f h.gain h.loadingError h.parasitic h.amplifier h.noiseBound h.adc
  exact (member_iff ..).mpr ⟨h.band,h.listed,outward m h.low h.high,rfl⟩

theorem trace_match (hs : List (Trace E)) :
    matchesAll (hs.map Trace.site) (hs.map (fun h => h.band.code)) := by
  induction hs with
  | nil => trivial
  | cons h hs ih => exact ⟨trace_inside h,ih⟩

theorem trace_sound (hs : List (Trace E)) {cap : Nat} {guardOK : Bool} {reported : List Nat}
    (count : faults (hs.map (fun h => h.band.code)) ≤ cap)
    (verdict : classify guardOK (hs.map Trace.site) cap = .report reported) :
    reported = hs.map (fun h => h.band.code) := by
  exact sound ⟨trace_match hs,count⟩ verdict

theorem trace_excess (hs : List (Trace E)) {cap : Nat}
    (over : cap < faults (hs.map (fun h => h.band.code)))
    (sep : ∀ s ∈ hs.map Trace.site, ∀ j ∈ candidates s, ∀ k ∈ candidates s, j = k) :
    classify true (hs.map Trace.site) cap = .outside := by
  exact excess (trace_match hs) over sep

end Industrial

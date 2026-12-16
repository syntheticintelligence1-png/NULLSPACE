import Std

/- Exact voltage certificates, with no Mathlib dependency.
   The scale is 560. A unit current through the physical circuit corresponds to
   an integer right side of 560 in the scaled Kirchhoff equations. -/
namespace MeshBench
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

abbrev Edge := Nat × Nat
def grid (n : Nat) : List Edge :=
  (List.range (n*n)).flatMap fun i =>
    (if i % n + 1 < n then [(i, i+1)] else []) ++
    (if i+n < n*n then [(i, i+n)] else [])

def probes (n : Nat) : List Edge :=
  [(0,n-1), (n*n-n,n*n-1), (0,n*n-n+1)]

def pot (v : List Int) (i : Nat) : Int := v[i]?.getD 0
def flow (E : List Edge) (v : List Int) (i : Nat) : Int :=
  (E.map fun (a,b) =>
    if i == a then pot v a - pot v b else
    if i == b then pot v b - pot v a else 0).sum

def solves (n : Nat) (k : Int) (e t : Edge) (v : List Int) : Bool :=
  v.length == n*n && pot v (n*n-1) == 0 &&
  (List.range (n*n)).all fun i =>
    flow ((grid n).erase e) v i ==
      (if i == t.1 then k else if i == t.2 then -k else 0)

abbrev Table := List (List (List Int))
def goodTable (n : Nat) (k : Int) (table : Table) : Bool :=
  0 < k && (grid n).length == table.length &&
  ((grid n).zip table).all fun (e, row) =>
    row.length == (probes n).length &&
    ((probes n).zip row).all fun (t, v) => solves n k e t v

def signatures (n : Nat) (table : Table) : List (List Int) :=
  table.map fun row => (probes n).zipWith (fun t v => pot v t.1 - pot v t.2) row

def separated (s : Int) (a b : List Int) : Bool :=
  (a.zip b).any fun (x,y) => x + s ≤ y || y + s ≤ x

def allSeparated (s : Int) : List (List Int) → Bool
  | [] => true
  | a :: rest => rest.all (separated s a) && allSeparated s rest

/-- Candidate for the offset three-probe layout on arbitrary square grids.
    It asks for rational voltage witnesses at a common integer scale.
    This definition states a research target and proves nothing about general n. -/
def GridQuestion : Prop :=
  ∀ n : Nat, 3 ≤ n → ∃ (k : Int) (table : Table),
    goodTable n k table = true ∧ allSeparated 1 (signatures n table) = true

/-- Pointwise error lemma for readings in any common integer unit. -/
theorem no_common_reading (x y measured radius : Int)
    (hgap : x + 2*radius < y ∨ y + 2*radius < x)
    (hx : x-radius ≤ measured ∧ measured ≤ x+radius)
    (hy : y-radius ≤ measured ∧ measured ≤ y+radius) : False := by omega

def witnesses : Table := [
  [[1020, -180, -430, 460, 70, -120, 290, 120, 0], [540, 300, 250, 540, 350, 200, 730, 360, 0], [1000, 120, 100, 440, 140, 80, 180, -80, 0]],
  [[780, 220, -190, 60, 70, -40, 50, 40, 0], [300, 300, 250, 540, 350, 200, 730, 360, 0], [1080, 520, 340, 40, 140, 160, -60, -160, 0]],
  [[720, 470, -730, 410, 220, -170, 290, 170, 0], [480, 430, 190, 530, 380, 190, 730, 370, 0], [640, 410, 90, 310, 180, 90, 110, -90, 0]],
  [[420, 70, -280, 210, 70, -70, 140, 70, 0], [420, 350, 280, 490, 350, 210, 700, 350, 0], [658, 483, 308, 273, 91, 133, 70, -133, 0]],
  [[240, -170, -730, 90, -20, -10, 50, 10, 0], [480, 430, 430, 530, 380, 190, 730, 370, 0], [640, 410, 410, 310, 180, 90, 110, -90, 0]],
  [[504, 84, -280, 364, 28, -84, 224, 84, 0], [504, 364, 280, 644, 308, 196, 784, 364, 0], [630, 315, 210, 385, 105, 105, 140, -105, 0]],
  [[480, 110, -250, 290, 100, -50, 50, 50, 0], [240, 230, 190, 250, 260, 150, 970, 410, 0], [720, 410, 290, 470, 220, 170, -170, -170, 0]],
  [[504, 140, -280, 308, 196, -140, 224, 140, 0], [504, 420, 280, 588, 476, 140, 784, 420, 0], [574, 315, 210, 273, 161, 105, 84, -105, 0]],
  [[420, 70, -280, 210, 70, -70, 140, 70, 0], [420, 350, 280, 490, 350, 210, 700, 350, 0], [714, 483, 364, 385, 371, 245, 70, -245, 0]],
  [[300, -60, -430, 100, -50, -240, 50, 0, 0], [780, 740, 730, 820, 710, 720, 970, 560, 0], [760, 520, 460, 440, 340, 400, 220, 0, 0]],
  [[480, 110, -250, 290, 100, -50, 290, 50, 0], [720, 550, 430, 890, 500, 310, 1450, 250, 0], [720, 410, 290, 470, 220, 170, 470, -170, 0]],
  [[540, 180, -190, 340, 190, 0, 290, 240, 0], [1020, 900, 730, 1140, 950, 560, 1450, 1200, 0], [360, 120, 60, 40, -60, 0, -180, -400, 0]]]

def readings : List (List Int) := [[1450, 730, 1080], [970, 730, 1240], [1450, 730, 730], [700, 700, 791], [970, 730, 730], [784, 784, 735], [730, 970, 890], [784, 784, 679], [700, 700, 959], [730, 970, 760], [730, 1450, 890], [730, 1450, 760]]

theorem bench_kirchhoff : goodTable 3 560 witnesses = true := by decide +kernel
theorem bench_drops : signatures 3 witnesses = readings := by decide +kernel
theorem bench_gap : allSeparated 56 readings = true ∧ allSeparated 57 readings = false := by
  decide +kernel

theorem bench_three : ∃ (k : Int) (table : Table),
    goodTable 3 k table = true ∧ allSeparated 1 (signatures 3 table) = true := by
  refine ⟨560, witnesses, bench_kirchhoff, ?_⟩
  rw [bench_drops]
  decide +kernel

#print axioms bench_three
#print axioms bench_gap
#print axioms no_common_reading
end MeshBench

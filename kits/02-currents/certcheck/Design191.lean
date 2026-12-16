import Inverse191

/-!
The actual zero-based K=1 minor. All formulas below use natural representatives
modulo 191. Adding 191 before subtraction prevents truncation in ℕ. In particular
the diagonal Hessian correction is 190 r⁻³ and 64 represents 1/3.
-/

namespace Minor191
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

def labels : List (ℕ × ℕ) :=
  [(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),
   (5,1),(2,1),(6,1),(4,1),(7,1),(3,1)]

def label (r : ℕ) := labels.getD r (0,0)

theorem ordering : ∀ r : Fin 15,
    digit orderCode r.val = 2 * (label r.val).1 + (label r.val).2 ∧
    1 ≤ (label r.val).1 ∧ (label r.val).1 ≤ 8 ∧ (label r.val).2 ≤ 1 := by
  decide +kernel

theorem distinct_labels : ∀ r s : Fin 15, label r.val = label s.val → r = s := by
  decide +kernel

def signed (t : ℕ) : List Int :=
  if t = 0 then [1,-4,3,-1,-2,3,3,-1,-2] else [0,-2,3,-3,0,4,-2,1,-1]

def current (t j : ℕ) : ℕ := ((signed t).getD j 0 % 191).toNat

theorem balanced : ∀ t : Fin 2, (signed t.val).sum = 0 ∧ (signed t.val).length = 9 := by
  decide +kernel

/-- Translate all points by (1,1,0), so the center becomes (1,1,1).
The pads are the lexicographic 3 by 3 square at height zero. -/
def coord (i k : ℕ) := if k = 0 then i / 3 else if k = 1 then i % 3 else 0
def dif (a b : ℕ) := (a + 191 - b) % 191
def offset (i k : ℕ) := dif (coord i k) 1
def triple (f : ℕ → ℕ) := f 0 + f 1 + f 2
def padSq (i j : ℕ) := triple (fun k => dif (coord i k) (coord j k) ^ 2) % 191
def ctrSq (i : ℕ) := triple (fun k => (offset i k)^2) % 191

/-- The choices for 4 and 8 follow by multiplicativity from √2. -/
def radical (s : ℕ) : ℕ :=
  if s = 1 then 1 else if s = 2 then 134 else if s = 3 then 24 else
  if s = 4 then 134^2 else if s = 5 then 177 else if s = 8 then 134^3 else 0

def invRad (s : ℕ) : ℕ :=
  if s = 1 then 1 else if s = 2 then 67 else if s = 3 then 8 else
  if s = 4 then 96 else if s = 5 then 150 else if s = 8 then 129 else 0

def radicalCheck (s : ℕ) : Prop :=
  radical s ^ 2 % 191 = s ∧ radical s * invRad s % 191 = 1

theorem radicals : 3 * 64 % 191 = 1 ∧ ∀ i j : Fin 9,
    radicalCheck (ctrSq i.val) ∧ (i ≠ j → radicalCheck (padSq i.val j.val)) := by
  unfold radicalCheck
  decide +kernel

def grad (i k : ℕ) := offset i k * invRad (ctrSq i)^3 % 191

def hess (i a k : ℕ) :=
  let r := invRad (ctrSq i)
  (3 * offset i a * offset i k * r^5 + (if a = k then 190 else 0) * r^3) % 191

def inner3 (a b : ℕ → ℕ) := triple (fun k => a k * b k) % 191

/-- Nine independent diagonals, inverse distance, twice gradient contraction,
three derivatives, then one-third Hessian contraction. Body columns have
zero diagonal because the independent self columns are retained. -/
def coeff (i j l : ℕ) : ℕ :=
  if i = j then (if i = l then 1 else 0)
  else if l < 9 then 0
  else if l = 9 then invRad (padSq i j)
  else if l = 10 then 2 * inner3 (grad i) (grad j) % 191
  else if l < 14 then
    2 * (inner3 (hess i (l-11)) (grad j) + inner3 (hess j (l-11)) (grad i)) % 191
  else (triple (fun k => inner3 (hess i k) (hess j k))) * 64 % 191

/-- Pad i against reference pad zero, drive t. -/
def measurement (i t l : ℕ) : ℕ :=
  total (fun j => current t j * dif (coeff i j l) (coeff 0 j l)) 9 % 191

def designRow (r l : ℕ) := measurement (label r).1 (label r).2 l
def design : Mat := liftRows designRow

theorem raw_entries : ∀ r l : Fin 15, designRow r.val l.val = entry tableCode r.val l.val := by
  decide +kernel

theorem match_minor : design = minor := by
  ext i j
  change ((designRow i.val j.val : ℕ) : ZMod 191) = ↑(entry tableCode i.val j.val)
  rw [raw_entries]

theorem design_left_inverse : candidate * design = 1 := by
  rw [match_minor, left_inverse]

theorem recovery (v : Fin 15 → ZMod 191) : candidate.mulVec (design.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, design_left_inverse, Matrix.one_mulVec]

theorem identifiable : Function.Injective design.mulVec :=
  Function.LeftInverse.injective (g := candidate.mulVec) recovery

/-- A vector has eight nonreference pads, each observed for both drives. -/
def allData (v : Fin 15 → ZMod 191) (a : Fin 8) (t : Fin 2) : ZMod 191 :=
  ∑ l : Fin 15, (measurement (a.val+1) t.val l.val : ZMod 191) * v l

theorem allData_identifiable : Function.Injective allData := by
  intro u v h
  apply identifiable
  funext r
  obtain ⟨_,hp,hq,ht⟩ := ordering r
  let a : Fin 8 := ⟨(label r.val).1 - 1, by omega⟩
  let t : Fin 2 := ⟨(label r.val).2, by omega⟩
  have ha : a.val + 1 = (label r.val).1 := Nat.sub_add_cancel hp
  have hrow := congrFun (congrFun h a) t
  unfold allData at hrow
  rw [ha] at hrow
  exact hrow

end Minor191

#print axioms Minor191.ordering
#print axioms Minor191.distinct_labels
#print axioms Minor191.balanced
#print axioms Minor191.radicals
#print axioms Minor191.raw_entries
#print axioms Minor191.match_minor
#print axioms Minor191.design_left_inverse
#print axioms Minor191.recovery
#print axioms Minor191.identifiable
#print axioms Minor191.allData_identifiable

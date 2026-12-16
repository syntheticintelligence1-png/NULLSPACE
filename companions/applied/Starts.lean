import Std
/- Five small, independent starting lemmas. They are finite checks or simple
   lower bounds. None assumes the desired research result. Lean 4.19.0. -/
namespace Starts
set_option maxRecDepth 4096

namespace Water
/-- Unit pipe sections laid in series. A withdrawal at depth i changes
    the head at a tap of depth d proportionally to the shared path min i d.
    Each list entry is one unit of extra withdrawal. -/
def loss (d : Nat) (withdrawals : List Nat) : Nat :=
  (withdrawals.map (min d)).sum
def observation (taps : List Nat) (w : List Nat) :=
  (w.length, taps.map fun d => loss d w)
theorem ambiguity :
    observation [3] [1,3] = observation [3] [2,2] ∧
    observation [2,3] [1,3] ≠ observation [2,3] [2,2] := by decide +kernel
end Water

namespace Switch
abbrev Link := Nat × Nat
abbrev Slot := List Link
def compatible (s : Slot) : Bool :=
  ((s.map Prod.fst).eraseDups.length == s.length) &&
  ((s.map Prod.snd).eraseDups.length == s.length)
/-- Test every starting position, including wraparound. -/
def serves (cycle : List Slot) (link : Link) (p : Nat) : Bool :=
  (List.range cycle.length).all fun t =>
    (List.range p).any fun j =>
      (cycle[(t+j)%cycle.length]?.getD []).contains link
def works (req : List (Link × Nat)) (cycle : List Slot) : Bool :=
  !cycle.isEmpty && cycle.all compatible &&
  req.all (fun (e,p) => serves cycle e p)
/-- A full open target. A finite bipartite graph has a natural label on each
    side. At an endpoint the integer numerator uses common denominator D.
    Every link in the input has a positive deadline dividing D. -/
def SwitchQuestion : Prop :=
  ∀ (graph : List (Link × Nat)) (D : Nat), D > 0 →
    (graph.map Prod.fst).Nodup →
    (∀ ep ∈ graph, ep.2 > 0 ∧ ep.2 ∣ D) →
    (∀ i : Nat, 6 * (graph.map (fun ep => if ep.1.1 == i then D/ep.2 else 0)).sum ≤ 5*D) →
    (∀ j : Nat, 6 * (graph.map (fun ep => if ep.1.2 == j then D/ep.2 else 0)).sum ≤ 5*D) →
    ∃ cycle : List Slot, works graph cycle = true

def a : Slot := [(0,0),(1,1),(2,2)]
def b : Slot := [(0,1),(1,2),(2,0)]
def c : Slot := [(0,2),(1,0),(2,1)]
def req := a.map (·,2) ++ b.map (·,4) ++ c.map (·,12)
theorem example_load : 6*(6+3+1) = 5*12 := by decide
theorem schedule :
    works req [a,b,a,c] = true ∧ works req [a,a,b,c] = false := by decide +kernel
end Switch

namespace Tomography
abbrev Site := Int × Int
def insert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
/-- Equal sorted projections mean equal exact counts on every indexed line. -/
def view (d : Site) (sites : List Site) :=
  (sites.map fun p => d.1*p.1 + d.2*p.2).foldr insert []
/-- Distinct projection directions must have nonzero cross product.
    The following *candidate* strengthens the quadratic lower bound by a
    positive power. Its negation would also be informative. -/
def PowerImprovement : Prop :=
  ∃ k C : Nat, 0 < k ∧ 0 < C ∧
    ∀ (ds A B : List Site), 2 ≤ ds.length →
      ds.Pairwise (fun u v => u.1*v.2 ≠ u.2*v.1) →
      A.Nodup → B.Nodup → A.length = B.length → 0 < A.length →
      (∀ p ∈ A, p ∉ B) → (∀ d ∈ ds, view d A = view d B) →
      ds.length ^ (2*k+1) ≤ C*A.length^k

def a : List Site := [(0,0),(1,2),(2,1)]
def b : List Site := [(0,1),(1,0),(2,2)]
def normals : List Site := [(1,0),(0,1),(1,-1)]
theorem ghost :
    a.Nodup ∧ b.Nodup ∧ (a.all fun p => !(b.contains p)) = true ∧
    (normals.all fun d => view d a == view d b) = true ∧
    view (1,1) a ≠ view (1,1) b := by decide +kernel
end Tomography

namespace Segment
/-- Each row may be closed or have one contiguous interval of open leaves.
    For a binary row a closed gap occurs exactly when the remainder after
    the initial open run contains another open cell. -/
def oneRun (row : List Bool) : Bool :=
  !(((row.dropWhile (· == false)).dropWhile (· == true)).contains true)
def mask (w : Nat) (m : List (List Bool)) : List (List Nat) :=
  m.map fun row => row.map fun b => if b then w else 0
def add (a b : List (List Nat)) :=
  List.zipWith (List.zipWith (· + ·)) a b
def m1 := [[true,false,false],[true,true,true]]
def m2 := [[false,false,true],[true,true,true]]
theorem reuse :
    m1.all oneRun = true ∧ m2.all oneRun = true ∧
    oneRun [true,false,true] = false ∧
    add (mask 1 m1) (mask 1 m2) = [[1,0,1],[2,2,2]] := by decide +kernel
theorem two_levels_need_two (w : Nat) (x y : Bool)
    (h : (if x then w else 0) = 1) (k : (if y then w else 0) = 2) : False := by
  cases x <;> cases y <;> simp_all
end Segment

namespace Charge
/-- Two-slot adversary. First job y is due at the end of slot two and
    receives x in slot one. A second job of size y either appears for
    slot two or stays away. Offline costs are 2*y^2 or y^2/2 respectively.
    Cross-multiplication proves a 10/9 lower bound for rational schedules
    after clearing denominators, with a positive first job. -/
theorem two_futures (x y : Int) : 9*(x*x+(y-x)*(y-x)) ≥ 5*(y*y) ∨ 9*(x*x+(2*y-x)*(2*y-x)) ≥20*(y*y) := by
  have h : 0 ≤ (3*x-2*y)*(3*x-2*y) := by
    by_cases e : 3*x-2*y ≥ 0
    · exact Int.mul_nonneg e e
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add, Int.mul_assoc,Int.mul_left_comm x (2:Int), Int.mul_left_comm x (3:Int), Int.mul_left_comm y (2:Int),Int.mul_left_comm y (3:Int), Int.mul_comm y x] at *
  omega
theorem tight_example :
    9*(2*2+(3-2)*(3-2)) = 5*(3*3) ∧
    9*(2*2+(6-2)*(6-2)) = 20*(3*3) := by decide
end Charge
#print axioms Water.ambiguity
#print axioms Switch.schedule
#print axioms Tomography.ghost
#print axioms Segment.reuse
#print axioms Segment.two_levels_need_two
#print axioms Charge.two_futures
end Starts

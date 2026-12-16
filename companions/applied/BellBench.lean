import Std
/- An exact integer calculation for the six-mode, two-extra-photon baseline of
   Olivo & Grosshans (2018, Fig. 1). We use a real phase convention.
   Outputs 0,1 are d, outputs 2,3 are f, outputs 4,5 are g.
   Multiply columns 0,1 by sqrt(2) and divide the matrix by 2 for physical
   amplitudes. This rescaling is accounted for in the probability weights.
   No numerical threshold is used to decide if an outcome is ambiguous. -/
namespace BellBench
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def mat : List (List Int) :=
 [[1,0,1,0,1,0], [0,1,0,1,0,1], [-1,0,1,0,1,0], [0,-1,0,1,0,1],
  [0,0,1,1,-1,-1], [0,0,1,-1,-1,1]]
def amp (i j : Nat) : Int := ((mat[i]?.getD [])[j]?).getD 0
def wt (j : Nat) : Int := if j < 2 then 2 else 1
def dot (i j : Nat) : Int :=
  ((List.range 6).map fun k => wt k * amp i k * amp j k).sum
def ortho : Bool := (List.range 6).all fun i =>
  (List.range 6).all fun j => dot i j == (if i==j then 4 else 0)
theorem scaled_orthogonality : ortho = true := by decide +kernel

/-- All weakly increasing four-photon output tuples. -/
def outputs : List (List Nat) :=
  (List.range 6).flatMap fun a =>
    (List.range' a (6-a)).flatMap fun b =>
      (List.range' b (6-b)).flatMap fun c =>
        (List.range' c (6-c)).map fun d => [a,b,c,d]

/-- For a specified input word, sum over the output slots, including repeated slots. -/
def perm : List Nat → List Nat → Int
  | [], _ => 1
  | i :: rest, js => (js.map fun j =>
      let x := amp i j
      if x == 0 then 0 else x * perm rest (js.erase j)).sum
def mult : List Nat → Int
  | [] => 1
  | i :: is => (1 + (is.count i : Int)) * mult is
def colWeight (js : List Nat) := (js.map wt).foldl (· * ·) 1
/-- In units of 1/512. The Bell superposition contributes a factor 1/2.
    Each permanent contributes a factor 1/16 to the amplitude. -/
def weights (js : List Nat) : List Int :=
  let a := perm [0,3,4,5] js
  let b := perm [1,2,4,5] js
  let c := perm [0,2,4,5] js
  let d := perm [1,3,4,5] js
  let w := colWeight js
  [a+b,a-b,c+d,c-d].map fun x => x*x*w

def probs (js : List Nat) := (weights js).map fun x => x / mult js
theorem exact_division :
    (outputs.all fun js => (weights js).all fun x => x % mult js == 0) = true := by
  decide +kernel
#print axioms exact_division

def keep (p : List Int) : List Int :=
  if (p.filter (· != 0)).length == 1 then p else [0,0,0,0]
def sumRows (l : List (List Int)) :=
  l.foldl (fun acc row => List.zipWith (· + ·) acc row) [0,0,0,0]
def table : List (List Int) := outputs.map probs

theorem patterns : outputs.length = 126 := by decide +kernel
theorem normalization : sumRows table = [512,512,512,512] := by decide +kernel
theorem unambiguous : sumRows (table.map keep) = [512,512,128,128] := by decide +kernel
theorem average : 8 * (sumRows (table.map keep)).sum = 5 * (4 * 512) := by
  rw [unambiguous]
  decide
#print axioms average
#print axioms normalization
#print axioms scaled_orthogonality
end BellBench

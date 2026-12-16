import Decision

/-! A small batch reader for the exact kernel. The parser itself is unverified. -/
open Triage

def ints (line : String) : List String := (line.trim.splitOn " ").filter (· ≠ "")

def bands : List String → Option (List Band)
  | [] => some []
  | c :: r :: rest => do
    let center ← c.toInt?
    let radius ← r.toNat?
    let tail ← bands rest
    return {center, radius} :: tail
  | _ => none

def parseRow (n : Nat) (line : String) : Option Row := do
  let l :: tail := ints line | none
  let label ← match l with
    | "H" => some Label.H
    | "I" => some Label.I
    | "O" => some Label.Other
    | _ => none
  let (region, input) ← match tail with
    | "-" :: rest => some (none, rest)
    | _ => do
      let [x,y,z] ← bands (tail.take 6) | none
      pure (some (Box3.mk x y z), tail.drop 6)
  let data ← bands input
  guard (data.length == n)
  guard (label == .Other || region.isSome)
  return {label, data, region}

def parse (s : String) : Option (List Row × Nat × List Int) := do
  let first :: second :: rest := s.trim.splitOn "\n" | none
  let q ← first.trim.toNat?
  let y ← (ints second).mapM String.toInt?
  guard (!y.isEmpty && !rest.isEmpty)
  let rows ← rest.mapM (parseRow y.length)
  return (rows, q, y)

def showBand (b : Band) : String := s!"{b.center} {b.radius}"
def showRegion (b : Box3) : String :=
  s!"{showBand b.x} {showBand b.y} {showBand b.z}"

def runOne (s : String) : String :=
  match parse s with
  | none => "INDETERMINATE invalid-input"
  | some (rows, q, y) =>
    let verdict := match classify rows q y with
      | some .H => "BOX_H"
      | some .I => "BOX_I"
      | _ => "INDETERMINATE"
    let boxes := regions rows q y
    String.intercalate "\n" (s!"{verdict} {(survivors rows q y).length}" :: boxes.map showRegion)

def main (args : List String) : IO Unit := do
  let [path] := args | IO.println "INDETERMINATE missing-input"
  try
    IO.println (runOne (← IO.FS.readFile path))
  catch _ =>
    IO.println "INDETERMINATE unreadable-input"

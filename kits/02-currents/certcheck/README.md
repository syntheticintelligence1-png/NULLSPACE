# A kernel-checked nine-pad certificate

For the K = 1 reduced design in minimal.py, Lean proves an explicit
left inverse over ZMod 191 and injectivity of the map from 15 coefficients
to all 16 pad–drive readings. Prime 191 is checked separately. The data
model here is linear and finite.

## Rebuild

Use Lean 4.19.0, Mathlib v4.19.0, and Python 3.10 or later. From this
directory, with elan installed, run

~~~bash
lake update
lake exe cache get
lake env python3 build.py
~~~

The recorded run in check.log used the pinned Lean binary and a prepared
Mathlib cache on LEAN_PATH, then python3 build.py. The build uses a fresh
temporary directory for the three modules and checks 13 public declarations
after importing them together. Their axiom dependencies are contained in
propext, Classical.choice, and Quot.sound. Finite computations use
`decide +kernel`.

## Source and row convention

The local minimal.py is a byte-for-byte copy of the source used to export
this certificate. Its SHA256 is
`b1719542b494630333d8f5d10772c1fec2e7551f3e618edcaa9a0e59acf4bdda`.
The exporter inserts a capture of the rows just before elimination, then
selects the original rows according to the printed pivot order. Each
label is (pad, drive), zero-based, with pad 0 as reference.

~~~
(1,0) (1,1) (2,0) (3,0) (4,0) (5,0) (6,0) (7,0)
(8,0) (5,1) (2,1) (6,1) (4,1) (7,1) (3,1)
~~~

The omitted reading is (8,1). The 225 bytes, one residue per byte in
row-major order, have SHA256
`42e11e988188c8b28d1ebea2a566aed71fba0bf90371312eeeda765bf201e91a`.
The exporter also generates a candidate inverse by elimination. Running
python3 export_instance.py compares the file Data191.lean to the regenerated
data. Adding --write regenerates the file. Its hexadecimal literals put the
first entry in the least significant byte. The comments display the same
entries as rows of decimal residues.

## What Lean checks

- Design191.lean starts with the two signed current lists, a translated
  square grid, center, and chosen radicals. It checks current balance,
  row validity and distinctness, and the square roots and reciprocals at
  every distance used. It evaluates the gradient, Hessian, and coefficient
  formulas with natural representatives modulo 191, including the nine
  independent diagonal columns, then sums against each drive and subtracts
  the reference. Minor191.raw_entries verifies all 225 entries of this
  construction against the table.
- Inverse191.lean checks all 225 dot products and proves the matrix equality
  over ZMod 191 using a cast of the recursive sum to a finite sum. The dot
  product certificate has no axiom dependencies.
- Minor191.design_left_inverse proves candidate * design = 1 for the matrix
  obtained from the raw formulas. Minor191.recovery and Minor191.identifiable
  give exact recovery and injectivity. Minor191.allData_identifiable extends
  injectivity to the full set of eight reference differences per drive.

The Python script reports determinant 109. Lean proves invertibility via the
left inverse without checking that numerical determinant. The formal claims
concern the given modular formulas. They do not establish the analytic
derivation, a lift to characteristic zero, physical identifiability, or
the K = 2,3 examples.

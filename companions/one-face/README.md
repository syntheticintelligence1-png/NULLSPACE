# One-face inverse problems

Research drafts and reproducible checks, 15 December 2026. These materials extend the supplied resistor-grid manuscript. The two PDFs are in manuscripts. Only the portions listed under formal verification are Lean theorems.

## Start here

1. One-Face.pdf treats an n by n by n nearest-neighbor resistor network. The measurement model is on page 1. The difficult pair and invisible corner are on page 2. The cosine protocol is on page 8. Page 13 gives an integer-arithmetic noise certificate at n = 16.
2. Finite-Electrodes.pdf studies the complete electrode model on a homogeneous half-space and cube with small circular electrodes. It also gives a finite two-pad criterion. This paper is an analytic draft with no Lean or clinical validation.
3. The most substantial formal result is the exact two-opening obstruction. The sharp single-fault exponent, its protocol's full stability proof and the finite-electrode asymptotics are written arguments for independent review. No priority claim is made.

The network protocol uses 21 spatial current patterns with access to all n² individual nodes on one face. Currents and readout weights each have ℓ¹ norm at most one. The background is uniform up to a fixed scale. Per-node series resistances can differ arbitrarily but stay fixed between patterns. The proof accounts for bounded errors in normalized transfers under ideal programming. The units depend on the reference conductance and current. Neither prototype tests nor clinical implications follow.

## Formal verification

The formal directory is independent of the original 44 modules. It pins Lean and Mathlib to 4.19.0. With elan and network access for the initial setup, run the following from this directory.

~~~bash
cd formal
lake update
lake exe cache get
lake env python3 build.py
~~~

Alternatively run python3 build.py directly with the pinned lean on PATH and the Mathlib and dependency build directories already on LEAN_PATH. This second route produced check.log. The script uses a temporary output directory, imports all modules jointly and checks the printed dependencies of 14 theorems. Each reported set is contained in propext, Classical.choice and Quot.sound.

- Leaf.lean proves the hidden-vertex reduction for a finite weighted core and a partial-loss ambiguity for a degree-two hidden corner.
- Cube.lean proves the cube adjacency and cuts, connectivity and equal face voltage relations at every side length at least two. Look for HiddenCorner.Cube.cube_obstruction and retained_edges.
- CubeResponse.lean proves HiddenCorner.Cube.unique_response. For every balanced face current, a unique grounded face voltage works for all three choices of surviving spoke.
- Commute.lean proves pointwise series cancellation, cross multiplication for the common background term and error inequalities given the transfer equation.
- CornerJets.lean checks the polynomial cancellation and quartic difference, the allowed choice of matched losses and a conditional product estimate. It assumes the drop inequalities for that estimate. It does not derive the Taylor remainders or sum the modes.

The log original-44-rebuild.log records a separate successful rebuild of the supplied archive with the same Lean version. The original manuscript, sources and compiled objects are excluded. The original archive manifest was checked before the rebuild. input-checksums.txt identifies both inputs.

## Finite verification and experiments

Use Python 3.10 or later with assertions enabled. The integer check uses the standard library alone.

~~~bash
cd experiments
python3 certify16.py
~~~

The integer checker encloses trigonometric factors by half-angle identities, solves the shifted path recurrence and computes 14 projected coordinates for all 11,520 edges at n = 16. It uses 16 drives selected from the full set. A sorted comparison checks all normalized signature pairs. The finite conclusion relies on the stated response formulas and ideal synthesis. See certificate16.txt. This run is a computer-assisted argument separate from the formal development.

For the floating-point tests install NumPy and SciPy. Tested with NumPy 2.3.5 and SciPy 1.17.0. From experiments run the following.

~~~bash
python3 verify.py
python3 decode.py
python3 directions.py
~~~

- verify.py checks the forward model against direct solves, exercises the contact algebra with auxiliary low-frequency masks at n = 8, compares all three corner-opening scenarios and tests the n⁻¹⁰ obstruction through n = 128. Its table uses ordinary pairs with ℓ¹ norm two and edge gains 4/5 and 1/5. The analytical example uses 1/2 and 1/8, the same ratio. See verification.txt.
- decode.py implements the 21-drive protocol at n = 16 with six independent damaged-electrode solves. It tests angular and clipped Euclidean decoding. The 252 triples include 15 duplicates, giving 237 distinct ordered triples and 236 coordinates after omission of the zero anchor. See decoder.txt.
- directions.py tests all 110,995,965 unordered pairs of normalized templates across n = 15 and n = 16. It checks the normalized directions, separate from the absolute transfer bound. See directions.txt.

No extra meter noise was added in the forward tests. Small changes in floating-point residuals are expected across platforms. None of the numerical tests constitutes a proof of the all-size exponent.

## Rebuilding the notes

Using a standard TeX Live installation with pdfLaTeX and the packages in design.tex, run the following from manuscripts.

~~~bash
pdflatex -halt-on-error One-Face.tex
pdflatex -halt-on-error One-Face.tex
pdflatex -halt-on-error Finite-Electrodes.tex
pdflatex -halt-on-error Finite-Electrodes.tex
~~~

The SHA256SUMS file covers all payload files except itself. Run sha256sum -c SHA256SUMS from the kit root before regenerating the outputs.

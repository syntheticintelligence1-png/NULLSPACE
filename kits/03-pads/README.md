# Finite pads, drifting contacts and the limits of electrical tomography

**Research archive · 16 December 2026 · Synthetic examples only**

Start with the 20-page paper in the paper directory. Pages 8–10 show why a noiseless reading can be ambiguous in the specified finite head models. Pages 12–18 give the positive four-layer construction and the three- and four-drive protocols. Page 19 describes the proof boundary.

## Reproduce the central comparison

Use Python 3.12 with assertions enabled. For the demo only, NumPy and SciPy suffice. From a fresh extraction in a Python environment, run

~~~sh
python -m pip install numpy==2.3.5 scipy==1.17.0
python -B demo.py
~~~

The demo checks the supplied hashes, verifies 2,324 small-subset overlap examples, recomputes the integer separator thresholds and decodes 291 shifted-pad volume simulations at each schedule's target noise level. It also constructs one observed voltage array from two contrasting synthetic inclusions with the same contact history. Both explanations are within the 60 dB budget. The decoder returns INDETERMINATE. The demo uses archived inputs and offline certificates. It does not rebuild the entire proof.

## How to audit

Use a working copy for regeneration. Some scripts replace generated files, including timing logs, so the archived hashes apply only to the original extraction. Install the full Python package list with `python -m pip install -r requirements.txt`. Follow the per-directory instructions for system libraries, manual mesh generation and Lean. The tested numerical environment was Linux x86-64. Mesh generation, orderings, timings and numerical proposals can vary across systems. Exact tests must pass for any replacements.

| Folder | Evidence and scope |
| --- | --- |
| paper | PDF, LaTeX sources and five vector figures. Run figures.py and then run pdflatex twice on Finite-Pad-Tomography.tex. |
| truth | Independent head forward solver, 416 drifting-contact records and 208 fixed-contact operator records. Includes an algebraic cross-check and a mesh study. |
| engine | Separate cubical inverse, rational trial energies, 5,824 noise replays, all-current bounds and a Lean input. |
| collision | Six matched pairs and 120 existence certificates for exactly coincident finite-model records. Includes both nominal and finer mesh replays. |
| tiles | Hypothetical segmented-pad and resistive-film study for two known pairs. |
| stack | Four-layer graph, exact rational response bounds, integer cuts, circuit simulations, sharp outer-set threshold and physical overlap examples. |
| solid | Independent finite element solver for the conducting solid, full-face contact tests and refinement. |
| lift | Graph-to-solid constants and physical midpoint checks, shifted footprints and 2,328 sparse-schedule trials. |
| sparse | Minimum drive counts for a specified family of convex enclosures, all small-subset witnesses and exact radii. |
| formal | Seven Lean modules, an executable reader, pinned versions, source checker and recorded theorem dependencies. |

The following checks can be run from this directory on a Unix-like system. The last group is computationally heavier. See formal/README.md for the separate Lean check.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(cd truth && python -B verify.py)
python -B stack/verify.py
python -B stack/tight.py
python -B lift/check.py
python -B sparse/verify.py
python -B sparse/optimal.py
python -B engine/pair.py
python -B engine/replay.py
python -B lift/short.py
(cd collision && python -B integer_check.py --jobs 3)
(cd collision && CEM_INTEGER_DOTS=1 python -B audit_arithmetic.py)
~~~

## What travels beyond the examples

The disk and ellipsoid bounds rely on feasible trial functions and passive contacts. The classification rule relies on coverage of the actual state and measurement errors. Neither implication supplies patient-specific model coverage. H and I are assigned conductivities. The head experiment made zero determinate classifications, with no clinical sensitivity or safety claim. The exact equalities concern the archived dyadic finite systems. The higher-resolution comparison is numerical.

The positive study concerns a normalized four-layer specimen with either one severe vertical-link fault or none. It assumes known topology, high junction conductivity, ±0.1% independent connector variations, a common resistance factor from 0.75 to 1.25 and ideal delivered currents. A contact must stay on its assigned junction and cover at least one quarter of its face for the moving-pad bound. The schedules assume a hard Euclidean noise budget on the retained passive measurements. Decision benchmarks exclude acquisition. The model cannot certify arbitrary chips or battery chemistry.

No scanner, subject measurements, treatment instructions or medical current limits are provided. Do not use the code to make a patient decision.

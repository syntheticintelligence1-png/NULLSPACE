# Through the Stack | Paper 5 research kit

Start with [the paper](paper/Through-the-Stack.pdf). The result concerns the exact shared-tab permutation in Paper 4 of the supplied material. Three and four electrically parallel leaves serve as a numerical test specimen. The analysis requires a specific mechanical contrast, two accessible ends, a rigid-side acoustic model, measured parameter limits and qualified readouts. This is a conditional result, with no measured hardware data and no evidence for commercial readiness.

**First experiment.** Make two passive matched-thickness stacks, one with full-area gas layers in positions 1, 2, 4 and one with layers in 1, 3, 4. Test the 12 kHz velocity ratio under the stated load and error gates. See [the specimen plan](hardware/Traveler.md). The code does not operate a device.

## Reproduce

Python 3.12.16 was used. Install the packages in requirements.txt into a clean environment. Keep Python assertions enabled. From the extracted root run

~~~sh
python -m pip install -r requirements.txt
python -B verify.py
python -B verify.py --full
~~~

The default command checks archive hashes if present, regenerates the arithmetic certificates and count tables, runs independent small 3D direct solves, repeats the symmetry experiment and audits the archived field data in a temporary copy. The full option also recomputes all large 3D volume runs from the physical inputs, including heat diffusion. No GPU is required. The number of volumes counts degrees of freedom before elimination. The largest cases exploit separation on the discretized grid. Floating-point solver last digits and timings can differ across machines. Pass criteria use interval or inequality checks plus expected aggregate results. If the archive is intentionally modified the original manifest will detect the edits. Work in a copy without SHA256SUMS when conducting new experiments.

For Lean see [formal/README.md](formal/README.md). Run its checker separately or add --lean with the pinned toolchain and compiled Mathlib already on the paths. The dependency log is [formal/check.log](formal/check.log). Neither the Lean binaries nor third-party package sources are included. The formal results have explicit hypotheses. Ball evaluations, PDE derivations, measurement contracts, model closure, table generation and Python execution are external.

## Where to audit

| Location | Contents |
|---|---|
| [physics](physics/Materials.md) | Material provenance, loss caveats, thermal law, Arb certificates and compiled bounds |
| [count](count/README.md) | Exact integer intervals, scaling obstruction and gauge qualification |
| [transport](transport/README.md) | Independent volume operator, full sparse comparison, grid changes, raw fields, partial apertures and release tests |
| [engine](engine/README.md) | Integer reference decoder, demonstration, signed trials, all-direction tests and union routing |
| [hardware](hardware/Traveler.md) | Proposed specimen, per-mask dimensions, commissioning sequence and physical gates |
| [formal](formal/README.md) | Eleven source modules, Lean 4.19.0 checks and exact trust boundary |
| paper | Final PDF, LaTeX, plotting source and vector figures. Run python plots.py then pdflatex twice on Through-the-Stack.tex in that folder. |

The 40–60 dB convention uses absolute complex disk bounds on specified normalized observables. Raw instrument requirements can be stricter. Low-tone velocity errors refer to transmitted velocity. No healthy specimen is needed. The proposed calibration standards, metrology, dimensional stability, independent identification of the allowed family and physical error budgets are indispensable. A compatible model with no external closure is not a positive diagnosis. The planar-only routine can silently misinterpret patch defects when its family assumption is violated. See pages 16–18 before interpreting any output.

**Provenance.** The product names PET and interleaf in the source identify a numerical polymer row, independent of trade designation. The previous paper is not redistributed. The electrical argument and all necessary geometrical inputs are restated here. Vendor and paper links are provided within the notes. Prior ultrasound gas imaging is acknowledged on page 18. No literature priority, safety, or manufacturing claim follows from these tests.


# Coded monitors and the depth limit

This research package studies how much an electrical measurement can establish about an interior change. It includes proofs, an unbuilt mechanical test artifact, a silicon geometry study, independent forward simulations, a reference decoder and a Lean development. No measured wafer, battery, production-line or commercial results are included.

**Start with pages 20–21 of paper/Coded-Monitors.pdf.** The tungsten test has no assigned fault resistance. A severe aggregate loss of conducting area forces a measurable change even with a finite load and no upper bound on defect resistance. The result uses the measured magnitude with a calibrated error bound, two accessible faces, specified terminal masks, current delivery and a metal-free collar. A sufficient example leaves 3/8 of the W over a total of 8 μm of a 48 μm structure. Different constrictions at different depths can give essentially the same response. The output is a pillar address or an abstention. No resistance value certifies universal integrity.

**Try the counterexample.** Run the following commands after extracting the entire folder. Use Python 3.12 and an environment with the versions in requirements.txt. Keep assertions enabled.

~~~sh
python -B demo.py
python -B engine/bottleneck.py
python -B engine/fixture.py
python -B verify_kit.py
~~~

The demo first withholds a decision, then shows the two-window model result and deliberately forces a model on out-of-family inputs to expose the failure. In the final checks a nominal-compatible reading is not labeled healthy. The 40 dB equal-cap example at 5225 ticks is ambiguous even though all sampled in-family replays were individually resolved. The closed family permits all combinations of specified window changes on separately addressed rails.

**Verification.** verify_kit.py checks SHA256SUMS and reruns the arithmetic, scan replays, small sparse checks, logical enumeration, array timing and placement checks in a temporary directory without changing originals. Timing depends on host load. For further experiments copy the folder before regenerating files, as changing a hashed file invalidates the original manifest. The scanner and Python run without network access after dependencies are installed. External toolchains and compiled libraries are not bundled.

| Folder | Audit target |
| --- | --- |
| paper | PDF, LaTeX and figure source. Run figures.py and pdfLaTeX from this directory. Keep neck.inc beside the main source. |
| formal | Rebuild instructions for Lean 4.19.0 and Mathlib, theorem sources and the dependency log. All 74 named results are conditional mathematical implications. No numerical PDE error certificate is claimed. |
| materials | Unit conversions, stock and process sources, dimensions, joint and silicon witnesses and exact rational checks. |
| layout | Coupon-Spec.pdf, STEP and DXF geometry, bill of metal pieces, guard patterns, pin assignments and separate W/Si GDSII slices. CAD dependencies are separate. |
| endbound | Spectral bounds and finite branch calculations for arbitrary measurable patch subsets with the specified landing floor. |
| engine | Integer decoder, hard-gate replay, bench telemetry, defect-screening threshold, test tables, timing and adverse cases. |
| volume | 3D finite-volume and tetrahedral forward generators. Full data and instructions for dense simulations. obstruction.md gives a proof about all end drives. |
| battery | Independent two-potential laminate model, energy certificates, exact overlapping signals and volume simulations. |

**How to read the counts.** The 28,200 coded trials use 2,820 model records including refined meshes, five dB levels and two signs. The W geometry test and the electrochemical laminate each use a different 49-record data set with 490 replays. The blind controls, extra geometry checks and gate injections are separate experiments. Counts are deterministic test cases and carry no estimated defect prevalence or population risk.

A hard 50 dB per-reading bound means relative magnitude error at most 0.00316228 in addition to listed instrument terms. An RMS SNR, an average over many pads, or a bound on a previous acquisition cannot replace it. Grossly high contact impedance can suppress a passive readout or cause loss of compliance. Unverified gates invalidate the conditional conclusion.

**Limits of transfer.** The predecessor's shared, top-only geometry has been changed to four contacts on two faces per address. Electrical isolation or explicit local silicon assumptions pay for scalability. The two-window insert is a test standard. It cannot infer the physical depth of arbitrary unknown changes. The battery screen uses an isolated laminate, and the printed film assumes grades and edge access that need development. The fast measurements of software cost exclude acquisition. Universal out-of-model detection is contradicted by the equal-data constructions in the paper. The head modality is outside this industrial study.


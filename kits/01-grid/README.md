# The price of sparse contacts in resistor-grid fault localization

Research draft and reproducibility package • 15 December 2026

Start with the companion Grid-Precision.pdf. Page 2 shows the optimal 20 by 20 layouts. Section 2 gives the precision obstruction. Sections 3 and 4 develop a matching analytic construction. Sections 5 through 7 give current patterns and decoders. Section 12 maps mathematical claims to the checks here.

## What is established

- Lean checks finite inequalities for arbitrary side lengths. They imply a full-boundary gap of order n⁻³ for full openings. The upper bounds for any fixed number of ordinary pairs are O(n⁻⁵) for full openings and O(n⁻⁶) for unknown losses in [0.1,1]. This rules out retaining a constant positive fraction with any fixed number of ordinary pairs. Necessary counts grow at least as n^(2/5) and n^(1/2), respectively.
- Distributed perimeter drives and voltage weights are a different instrument. Three weighted outputs from one drive attain order n⁻³ in the known unit grid. Two outputs attain order n⁻⁴ with uncertain losses. The structured-offset protocol handles unknown common conductance. See the formal map below for the separate unequal-contact protocol.
- The matching ordinary-pair sampling construction for sufficiently large budgets, the severity crossover, the ordinary-pair results on rectangles and anisotropic grids, and the asymptotic four-pair and parity results are manuscript arguments. Some supporting lemmas are checked separately. Independent review is needed.
- Exact finite computations verify the proposed AB, DC, AE triple over 3 ≤ n ≤ 1024. They leave the all-size conjecture open. The order at exactly three or four optimized ordinary probes is also open here.
- All circuits are mathematical models. The tests simulate one changed link at a time. Precise drive control, linear response, and the stated assumptions on bulk conductance and electrode stability matter. No hardware trial or priority claim is made.

## Rebuild the Lean project

Use an installation of elan, Git and Python 3.10 or newer. The toolchain and Mathlib release are pinned to v4.19.0. The first installation and cache fetch need network access. From the extracted Grid-Proofs directory run

```bash
cd formal
lake update
lake exe cache get
lake env python3 build.py
```

The recorded run used the same Lean version and a prepared Mathlib v4.19.0 cache on LEAN_PATH, with the build script invoked directly. You can use that route when you already have an environment for Lean and Mathlib. Build artifacts from this project are excluded from the archive. The script removes its own _checked directory each time. The default is three worker processes. Set JOBS=1 on a low-memory machine. It checks each .lean file, imports all 44 modules together and reports dependencies of the main theorems. See formal/check.log. The printed dependencies are drawn from propext, Classical.choice and Quot.sound.

### Formal proof map

In the formal sources m = n − 1. Coordinates start at zero. A rightward link starts at (x,y) and ends at (x+1,y). A downward link ends at (x,y+1). A fractional loss d changes the unit conductance to 1−d. Grid.Responds is a weak Kirchhoff equation for all test potentials. The primary formal statements use finite bounds, sometimes with conservative constants. Their asymptotic interpretation is given in the paper.

| Result | Entry points |
| --- | --- |
| Circuit existence, uniqueness of voltage differences and exact single-edge change | Energy.lean, Bridge.lean and Pairs.lean |
| Uniform separation by the complete boundary | Blind.complete_order in Complete.lean |
| Two sparse upper bounds for arbitrary ordinary pairs | Blind.universal_pairs in Universal.lean |
| Fraction lost, ambiguous noisy observations and guaranteed separation | Blind.fraction_barrier in Cost.lean, Blind.ambiguous and Blind.rim_unique in Noise.lean |
| Rescaling the damage interval | Blind.sparse_scaled in Scaling.lean |
| One signed measurement, two or three transfers and power-only variants | Single.lean, SingleUpper.lean, TwoOrder.lean, Decode.lean, TransferUpper.lean, Powers.lean and OnePower.lean |
| Raw measurements with structured offsets | Drift.lean, TwoDrift.lean |
| Independent contacts | Contact.lean, Correct.lean, Carrier.lean, Modes.lean and BarrierCode.lean |
| Supporting facts for other manuscript proofs | PathOrder.lean and Four.lean |

For the last instrumentation result, Grid.Contact.family_correct proves the generic circuit compensation identity given the current representations, support and size assumptions. Grid.Carrier.harmonic, Grid.Carrier.horizontal and Grid.Carrier.sides verify the alternating fields. Grid.Mode.concrete and Grid.Barrier.separation start from signal data satisfying specified bounds. Grid.Barrier.noisy_decode proves direct rounding under the stated closed error bound for the selected triple. Section 7 supplies the full instantiation, mode estimates, budgets and orientation argument on paper. There is no single end-to-end Lean theorem about this six-pattern implementation.

## Run the numerical checks

Development used Python 3.12.16. Install the packages in requirements.txt in a fresh virtual environment. The shell examples use Linux, bash, g++ with C++17 support, and Python with assertions enabled. Avoid the -O interpreter flag. From the extracted root run

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
cd experiments
python demo.py
python new_contact.py
python optimal_contact.py
```

- demo.py solves 5,728 damaged grids with structured offsets. Both raw decoders use no intact reading. Output is in demo.txt.
- new_contact.py uses two independent drive patterns with arbitrary series electrodes. It solves 3,004 cases. The two smaller raw signals in the paper are scaled down by 32 relative to the program. This factor is undone by the decoder. At n = 3 only the optional loss estimate uses a supplied conductance.
- optimal_contact.py uses six drive patterns, seven combined outputs, and a separate voltage difference for estimating bulk conductance and loss. It imports new_contact.py. For 2,992 independent damaged circuits it tries all 16 extreme sign combinations on the orientation output and selected triple. The test radius is (loss/c)/(8192 n³). The decoder receives only the size and readings. The noise stress test is on location. The loss and conductance error statistics use the unperturbed outputs. The two .log files contain the runs. Floating-point residuals vary by platform.

### Exact finite checks

From experiments, with the virtual environment active, run

```bash
g++ -O3 -std=c++17 verify.cpp -o verify
./verify 3 1024 > trial.csv
cmp trial.csv exhaustive.csv
g++ -O3 -std=c++17 verify_four.cpp -o verify_four
./verify_four 3 1024 > trial_four.csv
cmp trial_four.csv four.csv
python crosscheck.py > trial_small.csv
cmp trial_small.csv crosscheck.csv
python check_anisotropic.py
python check_rectangles.py
```

The first two commands that run a checker can each take several minutes. Use 3 20 to try a small range. Both CSV files record side length, successful prime and number of distinct signatures within the size. They happen to have identical rows. The first program checks three rank-one resistance changes under complete deletion. The second checks projective distinctness of four squared intact drops for AB, DC, AD, BJ. The latter handles arbitrary unknown nonzero changes to a single link. J is one vertex left of the bottom-right corner. See the programs for the direct modular checks of the Green function and probe potentials. Different reductions at a good prime certify distinct rational data. The tables store the prime choices and counts. Rebuilding and rerunning the programs regenerates the actual comparisons.

crosscheck.py instruments the first program and compares all three entries with exact rational solves through n = 12. For n ≤ 6 it also inverts every single-deletion circuit directly. The anisotropy and rectangle scripts are separate finite checks. No C++ or Python computation is in the trusted base of the Lean proofs.

### Global layout optimization

From experiments run

```bash
cd optimal
bash run.sh 3 20
python summarize.py
(cd n20 && python ../drift.py > drift.json)
```

The search creates temporary integer fields and projections in each size directory. Only source, candidate lists, logs, exact scores and summaries are packaged. A quick trial is bash run.sh 3 5. The complete run regenerates the bundled results and may take several minutes. The pass/fail filter uses integers, then fractions resolve the surviving layouts exactly. The geometric reductions, safe filter and tolerance enclosure appear in Section 1. Stored vertex IDs are y*n+x. All tabulated micro-ohm values are half the worst-case gap. For closed coordinate error bounds the actual guarantee requires strictly smaller error.

## Rebuild the paper

From the extracted root, use a TeX environment with Tectonic. The two vector plots are included. The first command below regenerates them from the bundled results and can be skipped.

```bash
cd paper
python figures.py
tectonic Grid-Precision.tex
```

The PDF is supplied separately for reading. The archive supplies its sources. Verify the original archive contents before regenerating outputs by running sha256sum -c SHA256SUMS at the extracted root.

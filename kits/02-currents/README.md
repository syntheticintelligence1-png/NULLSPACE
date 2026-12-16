# Two currents for three-dimensional impedance tomography

This package accompanies a mathematical research draft. The work concerns the complete electrode model in a half-space or a ball, with finite circular electrodes in an open boundary patch. It includes analytical proofs, Lean proofs of selected finite statements, exact arithmetic certificates and synthetic experiments. There are no human or phantom data. Priority, clinical performance and device tolerances are unresolved.

## Read first

- manuscript/Electrode-Findings.pdf is the two-page brief.
- manuscript/Two-Currents.pdf is the full paper. Page 5 links to each section. The TeX files and vector plots are beside the paper.
- lab2/README.md describes the numerical model, seeds, units, thresholds, methods and failed reconstructions. lab2/FOUR.md describes the separate 48-disk calculation.
- Each Lean directory has its own README, version pins and check.log. The earlier lattice project is unnecessary for any of these builds.

## What to scrutinize

| Question | Paper sections | Evidence in the kit |
| --- | --- | --- |
| Can two currents suffice with all static contacts unknown? | 1–7 and 13 | Uniform electrode estimates, infinite rank, sampling and the one-current obstruction. See formal2 for conditional algebra. |
| What can a small sphere reveal about material properties? | 8–11 | The two scattering coefficients, explicit designs in certificates/minimal.py, a modular left inverse in certcheck and conditioning in certificates/nine.py. |
| What is lost as the patch shrinks? | 12 | Taylor terms, finite disk rescaling and the lateral offset transition. See certificates/aperture.py and aperture_sweep.py. |
| What if contacts change before every reading? | 14–21 | Disjoint currents, adaptive upper and lower bounds, and an all-current ambiguity. See adaptivecheck, lab2/holdout.csv and lab2/four.txt. |
| Can electrode coordinates be estimated too? | 22 | Two fixed anchors, a finite-field test in certificates/anchor.py, synthetic tests in lab2/mobile.csv and twelve.csv. |
| What happens to a cluster? | 23 | A weighted bound in a highly dilute regime. See crowdcheck for the moment part of its sharpness argument. |
| How reliable are the numerical fits? | 24 | Scripts, logs and individual failed cases in lab2. |

The main static local count concerns a neighborhood of a specified body. The larger global count is sufficient. The general proof uses small positive electrodes with unknown size thresholds and ideal current control. Contact variation within one electrode is excluded. The weighted spacing result assumes fixed K and radii much smaller than center spacing. The feedback error exponents concern the body with ideal voltage readings and worst-case changes in contacts. They do not give a practical noise budget. The new four-passive calculation tests a single mechanism with the true body used for design. The 20-pad adaptive inverse tests a different, two-passive implementation.

## Integrity and exact checks

From the unmodified extracted package, check the hashes before running scripts that regenerate files.

~~~bash
sha256sum --check SHA256SUMS
python3 certificates/minimal.py
python3 certificates/aperture.py
python3 certificates/anchor.py
python3 crowdcheck/witness.py
python3 certcheck/export_instance.py
~~~

These commands use standard Python. Each certificate prints its own parameters or reconstructs the instance from the supplied source. The corresponding text files contain the recorded outputs. Numerical Jacobian tests need NumPy and SciPy. The small-ball and aperture certificates use different matrices, even where they have the same dimensions and currents.

## Lean 4

The 14 modules have 79 checked public dependencies across four independent builds. The source was compiled under Lean 4.19.0 with Mathlib v4.19.0. Standard Lean axioms are allowed. No compiled dependencies are included. For a fresh build, install elan and Python and run the following with access to the pinned dependencies.

~~~bash
for project in formal2 certcheck adaptivecheck crowdcheck
do
  (
    set -e
    cd "$project"
    lake update
    lake exe cache get
    if test "$project" = crowdcheck
    then lake env python3 check.py
    else lake env python3 build.py
    fi
  ) || exit 1
done
~~~

If Lean and the Mathlib cache are already available on PATH and LEAN_PATH, use the four direct commands instead.

~~~bash
python3 formal2/build.py
python3 certcheck/build.py
python3 adaptivecheck/build.py
python3 crowdcheck/check.py
~~~

| Package | Modules | Dependency checks | What was checked |
| --- | ---: | ---: | --- |
| formal2 | 7 | 34 | Stability inequalities, contact correction, finite search, diagonal removal and the material map |
| certcheck | 3 | 13 | Nine-pad arithmetic from input coordinates and currents through the 15 by 15 minor and an explicit modular left inverse |
| adaptivecheck | 3 | 26 | Elimination of error terms in both adaptive gains, common histories and convergence of corrected fits |
| crowdcheck | 1 | 6 | Confluent moment uniqueness and cancellations for general K |

The modular proof concerns the specified finite map over ZMod 191. The passage back to the real point kernel is a paper proof. The continuum model, asymptotic expansion, rank and sampling theorems, aperture law, construction of adaptive currents and PDE lower bounds remain analytical. The scripts do not formalize those claims. The Lean files in this archive were checked independently of the older grid work.

## Numerical verification

Reported runs used Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. Follow lab2/README.md to regenerate the datasets. To verify the stored coordinates and run only the diagnostic sweeps, use the commands below.

~~~bash
python3 -m pip install -r lab2/requirements.txt
python3 certificates/nine.py
python3 certificates/aperture_sweep.py
cd lab2
python3 audit.py
python3 audit_adaptive.py
python3 holdout.py --audit
python3 four.py
~~~

The audits check 480 static fit records, 114 adaptive records and 72 paired records on 24 additional bodies at three disk radii. Several comparisons reuse the same body and noise. The audits recompute metrics from recorded coordinates. They are separate from re-running the nonlinear solvers. Run holdout.py without the audit flag to repeat the paired fits. On a machine with limited RAM, set JOBS=1. Different numerical libraries can change near-tied selections or stopping iterations.

## Manuscript

From the package root, with a LaTeX distribution including amsmath, amsthm, geometry, booktabs, xcolor, fancyhdr, titlesec, graphicx and hyperref, use the included PDF figures.

~~~bash
cd manuscript
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error Two-Currents.tex || exit 1
  pdflatex -interaction=nonstopmode -halt-on-error Electrode-Findings.tex || exit 1
done
~~~

To regenerate the two vector figures before compiling, run python3 charts.py in manuscript with the numerical dependencies and Matplotlib 3.10.8. It reads the stored experiments and recreates the seeded layout. No external data are required.

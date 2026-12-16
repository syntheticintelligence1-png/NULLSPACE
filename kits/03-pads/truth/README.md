# Independent synthetic head data

This is a numerical phantom benchmark. It contains no patient data, clinical evidence, permissible-current specification or treatment rule. H and I denote deliberately assigned higher and lower conductivity spectra. The labels require a separate link to actual pathology. N is the unperturbed phantom. No scanner baseline is needed to read a record.

## Contents

- `scans.npz` contains 416 noiseless simulated scans of 16 deformed shapes. Each shape has two contact ranges and 13 states, comprising one N state and H and I at both sites at each of 10, 20 and 30 mL. All these cases are paired, with repeated measurements on the same body and correlated nuisance samples. They are not 416 independent subjects. Add noise downstream.
- `U[i,f,d,e]` gives complex volts in a zero-electrode-mean gauge for scan, frequency, drive, electrode. `I[d,e]` gives amperes, `freq[f]` gives hertz and `z[i,f,d,e]` gives complex specific contact impedance in Ω m². With `p=passive[d]` the 18 sorted undriven IDs, `Y[i,f,d,:]` gives the 17 voltage differences `U[i,f,d,p[1:]] - U[i,f,d,p[0]]`. Differences have correlated noise when formed from noisy raw voltages.
- `operators.npz` is a separate controlled experiment with 208 records. `R[i,f,:,:]` maps balanced currents to mean-zero electrode voltages in Ω, with projection onto the balanced space on input. This is a full linear operator at fixed contacts, *not* a representation of the drifting scans. `z[i,f,:]` has magnitude 0.0005 on electrode 0 and 0.5 on every other electrode, with a common −30° phase.
- Both archives include `body`, `label`, `location`, `volume` in mL, `actual_ml` by lesion quadrature and `center` in mm. The control's center is a zero placeholder. Only scans have `spread` (100 or 1000). `scans.csv` follows the scan order with zero-based indices. `bodies.json` records actual geometry, integration areas, mesh sizes and algebraic checks. Keep truth-only keys out of inference. In particular, do not supply the unperturbed readout, realized centers, z or geometry to a zero-baseline classifier.
- `audit.json` compares a direct uncondensed solve at one operating point to the reduced solver. `refinement/` contains a finer discretization of body 0 and per-pair mesh differences. Head simulation time belongs to offline data generation.

## Physical choices

Axes are 85, 100 and 95 mm with z up. Let u be a unit vector, and r the ellipsoidal surface vector obtained by multiplying u by the axes. The outer boundary moves by up to 2.9 mm along r with a smooth trigonometric function on a rotated sphere. Inward radial thicknesses are 5 mm of scalp, 6 mm of skull multiplied by a spatially varying factor between 0.8 and 1.2, and 2 mm of CSF. The rest is homogeneous brain. Body IDs seed the orientation and phases. Each layer is isotropic. This gives a shell phantom rather than segmented anatomy. It omits the face, neck, folds, ventricles, edema, white/gray matter variation, skull openings and other realistic structures. The interior volume exceeds 2 L. Its two spherical test sites do not span the brain.

| Nominal frequency | Scalp | Skull | CSF | Brain | H | I |
|---|---:|---:|---:|---:|---:|---:|
| 10 kHz | 0.40 | 0.012 | 1.65 | 0.25 | 0.70 | 0.16 |
| 100 kHz | 0.43 | 0.015 | 1.75 | 0.30 | 0.72 | 0.23 |

Bulk conductivities in S/m are illustrative design inputs. Bulk phase is zero. The superficial sphere is centered at (34, 0, 40) mm and called cortical for indexing. The deep sphere is at (−15, 5, 5) mm. Radii are computed from the specified volumes.

Twenty electrodes of 12 mm chord radius occupy two rings in the upper patch. Polar angles of u are 28° and 63°. Eight azimuths start at 0° and twelve azimuths start at 15°, equally spaced within each ring. A random tangent perturbation of magnitude 1 to 2.5 mm is applied before reprojecting to the surface. Chordal disk membership uses distance to the displaced electrode center. Drive pairs are (j, j+4) for j from 0 to 3 and (j, j+6) for j from 8 to 13. The ±0.5 mA normalization is for simulation only. No hardware compliance, heating, tolerability or safety test is implied.

At each frequency and drive the impedance magnitudes range exactly from 0.0005 to 0.05 or 0.5 Ω m². A random base log-profile, frequency offsets and per-drive perturbations are normalized to attain the specified endpoints. Phases range from −60° to −5°. Only two frequency samples are used. They are not constrained by a fitted causal electrode or tissue spectrum. The two spread settings share normalized profiles and phases. Within each setting the full contact history repeats across tissue states for a matched comparison. No constant-contact assumption links different drives.

## Numerical method

The code builds a geodesic mesh by splitting each icosahedral face into 18² triangles and projecting its vertices. The scalp, skull and CSF split into 2, 2 and 1 radial prism layers respectively. Three tetrahedra per prism use a consistent face diagonal. TetGen fills the brain with boundary facets held fixed. The continuous piecewise-linear Galerkin matrix includes all four materials. In each potentially cut element, 64 equal-volume subtetrahedra with four quadrature points each estimate the lesion fraction. Surface triangles split into 256 equal-area panels with centroid quadrature for disk membership and the contact mass form. All weak-form lengths are converted to meters.

For pad e write M for its surface mass matrix, m=M1 and a=1ᵀm. The electrode relation gives Uₑ=(mᵀu+zₑIₑ)/a. Substitution adds (M−mmᵀ/a)/zₑ to the left side of the body system and Iₑm/a to the right. This preserves current redistribution on passive as well as active electrodes. At each frequency, static condensation first retains surface basis functions that intersect pads and all nodes touched by the largest lesions. Each lesion changes the retained brain block. The code then eliminates that block, adds the contact terms and solves for each drift state with one ground node. Grounding fixes the nullspace. Voltages are recentered before storage.

The assembly checks total volume, electrode separation, sampled lesion confinement, Schur complement symmetry, the constant mode, full reduced residual including the grounded equation and reciprocity of the fixed-contact operator. The separate audit reassembles the monolithic complex electrode and volume form and grounds an electrode. Both solves share mesh, physics and quadrature. This comparison checks the algebraic reduction. It provides no continuum discretization bound.

The refinement run changes angular subdivision to 22, radial counts to 3/3/2 and reduces the requested brain volume limit. The comparison CSV reports two-frequency Euclidean differences over all drives. Each relative field difference uses the finer field norm as denominator. Paired H−I changes use the norm of the finer H−I change. The last two columns give the finer pair gap divided by the sum of finer field norms. Relative errors here measure sensitivity to discretization. They cannot certify convergence, the continuum response or a general discrepancy envelope.

## Reproduction

Use Python 3.12, NumPy 2.3.5, SciPy 1.17.0 and MeshPy 2026.1.1. The recorded run used the system METIS 5.1 library for ordering. A SciPy ordering fallback may require much more memory. TetGen and ordering differences can change floating-point results. Only NumPy is required to load the saved signals and run `python verify.py` for consistency checks. Do not use Python's optimized mode, which disables assertions. Run this from the directory containing `head.py`.

```bash
python -m pip install -r requirements.txt
for b in $(seq 0 15)
do
  python head.py --body "$b" --target runs || exit 1
done
python assemble.py --source runs
python audit.py
python head.py --n 22 --radial 3 --target refinement
python refinement.py
```

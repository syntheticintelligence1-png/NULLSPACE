# Can wiring the same finite pads differently suppress contact errors?

This is a synthetic design experiment on one known body and two prescribed pairs of lesions. The comparisons use the same finite model. They do not validate an inverse solver, estimate diagnostic performance or establish safety for a device. All numerical results use floating point. The algebra below is an exact statement about the finite model.

## Findings

Each of 20 upper-head footprints has 16 metal tiles. On the main mesh, the median change in the healthy passive signal relative to ideal uniform flux was as follows. Each row uses the same 12 sets of complex contacts, spanning 1,000-fold in magnitude and drifting between drives.

| Independently wired groups per footprint | RMS change | Change / cortical H-I contrast | Change / deep H-I contrast | Median largest terminal voltage difference |
|---|---:|---:|---:|---:|
| 1 | 600.77 µV | 13.92 | 28.48 | 0.818 V |
| 4 | 380.41 µV | 8.82 | 18.03 | 0.819 V |
| 16 | 192.98 µV | 4.47 | 9.15 | 0.830 V |

Thus splitting each footprint into 16 channels cut the median shift by 68%. The remaining shift still exceeded the lesion contrasts in norm. This comparison alone says nothing about their relative directions. The ideal uniform-flux H-I contrasts for 20 mL inclusions were 43.15 µV RMS at the more superficial site and 21.10 µV RMS at the deep site. The healthy computation is a diagnostic of contact influence, never an input to the pair test.

The second experiment adds a hypothetical calibrated areal resistance at every point of every contact. This requires through-thickness conduction with negligible lateral spreading. A single resistor in the lead does not change spatial current redistribution. Added resistance increases the drive voltage and can alter instrument noise and acquisition bandwidth.

| Re z floor in Ω m² | Largest direct film drop across a drive pair | Sufficient SNR for cortical pair | Sufficient SNR for deep pair |
|---|---:|---:|---:|
| 0.00025 | 0 V | overlap | overlap |
| 0.025 | 0.069 V | overlap | overlap |
| 0.25 | 0.696 V | >56.56 dB | >66.86 dB |
| 2.5 | 6.969 V | >53.71 dB | >60.19 dB |
| 5 | 13.939 V | >53.57 dB | >59.92 dB |

Here all 16 tiles are independent. The SNRs in the table round sufficient thresholds upward. Overlap means the two outer sets contain their common midpoint even without noise. It does not imply that real contacts attain it. Assumptions include one fixed known geometry, known inclusion location and size, exact current control, and an absolute bound on the combined passive data error. One complex contact per connected group may vary arbitrarily within its real-part floor for every drive. In the film rows the native contacts still span 1,000-fold, while the added resistance narrows the total range. The stated bound itself needs no upper limit on the contacts. A real source would have to reject drives that exceed compliance.

On the second mesh, the 16-channel, 0.25 Ω m² thresholds were 56.52 and 66.77 dB to nearest hundredth. At 5 Ω m² the deep threshold was 59.95 dB, leaving roughly 0.05 dB at 60 dB. That margin is far too small to extrapolate to hardware. Even the no-contact-error 20 mL deep pair required 59.65 dB on the main mesh and 59.69 dB on the second. A 60 dB result for the fixed pair says nothing about other sites, smaller lesions, healthy subjects, geometry uncertainty, biological labels, or a fixed false-negative rate. The two meshes give a sensitivity check only.

## Setup

Run these commands from this directory using the dependencies described in the sibling truth folder.

```sh
python tile_test.py
python tile_test.py --n 17 --samples 44 --count 6 --out check
```

The script imports the deformed tetrahedral phantom and FE assembly from `../truth/head.py`. It uses body 0, 10 kHz, ten 0.5 mA source-sink pairs, and real bulk coefficients. This is an example numerical current scale and carries no safety recommendation. The terms H and I denote simulated higher and lower conductivity inclusions, respectively. The term cortical is the simulator's name for the more superficial site. There are 153,437 and 178,383 tetrahedra. Contact quadrature uses 36² or 44² subtriangle centroids per face. The mesh can underresolve local contact fields, especially the narrow seams.

The 24 mm diameter footprints keep points within 12 mm of the specified surface centers. In projected coordinates, 0.75 mm insulating seams at −6, 0 and 6 mm on each axis divide every footprint into 16 physical tiles. The main mesh has roughly 359 mm² net active area per footprint. All comparisons preserve the same seams, areas and bulk material. Each footprint is wired as one equipotential group, four quadrants, or 16 independent terminals. The current on every driven group is proportional to its area. Every passive group has zero net current. Voltages within a passive footprint are area averaged, then 17 orthonormal Helmert contrasts are applied to its drive's 18 passive footprint voltages. The ten drives give 170 coordinates. RMS here means Euclidean norm divided by √170.

The drift trials use the helper's deterministic seeds 2900 onward and the 10 kHz slice. Native contact magnitudes span 0.0005 to 0.5 Ω m², phase lies between −60° and −5°, and all tiles within a footprint share the same realization for a paired comparison. A hypothetical added film contributes ρ − 0.00025 Ω m². The drift runs use 12 draws without film on the main mesh and six on the second mesh, plus two illustrative draws each at floors of 0.25 and 2.5. In the first six paired no-film draws the two meshes gave respective median 16-channel shifts of 192.46 and 180.80 µV RMS. The spread deserves a dedicated local refinement study.

## Finite contact bound

Take the real grounded bulk Schur matrix S, positive definite, and footprint load matrix B formed by area-weighted injection into all groups. A group's quadrature mass matrix M has area a = 1ᵀM1 and load b = M1. Its positive semidefinite within-group covariance is P = M − bbᵀ/a. Factoring P = CₑCₑᵀ and concatenating the columns gives C. Use the balanced footprint subspace throughout. With Z block diagonal, one scalar zₑ per group's columns, eliminating the terminal potentials gives the passive map

```math
Y=B^T(S+C Z^{-1}C^T)^{-1}B
  =G-F^T(A+Z)^{-1}F,
\qquad G=B^TS^{-1}B,\quad F=C^TS^{-1}B,\quad A=C^TS^{-1}C.
```

Direct contact drops vanish only on passive channels. For Re zₑ ≥ ρ > 0, write H = A + ρ Id and D = FᵀH⁻¹F. The code obtains D as G minus the passive body map at all zₑ = ρ. If X = H⁻¹ᐟ²(Z − ρ Id)H⁻¹ᐟ² then X is accretive. The identity ||(Id + X)v||² − ||(Id − X)v||² = 4 Re(v*Xv) proves that (X − Id)(X + Id)⁻¹ is a contraction. Consequently Y − (G − D/2) equals half of this contraction sandwiched between H⁻¹ᐟ²F and its transpose. For one drive i and passive contrast matrix Q the voltage vector belongs to the complex ellipsoid with center and shape

```math
c=Q(G-D/2)i,\qquad E=(i^TDi)QDQ^T/4,\qquad
\{c+E^{1/2}v:\|v\|_2\le1\}.
```

Splitting a group leaves G unchanged and removes a positive semidefinite between-subgroup variance from ΣP. Inversion reverses positive definite order, so D decreases in matrix order. The code checks this on each wiring refinement and checks containment for every sampled contact sequence. The asymptotic sizes of tiles never enter this argument.

For two bodies, a unit direction w gives the per-drive separation lower bound

```math
d=\max(0,w^T(c_H-c_I)-\sqrt{w^TE_Hw}-\sqrt{w^TE_Iw}).
```

The real centers suffice to choose a real witness for these complex ellipsoids. The script chooses w from a projection onto the larger ellipsoid of shape 2(E_H + E_I), then evaluates the displayed support functions. The direction is a sufficient witness and need not be optimal. Sum d² over the independent drives and divide its square root by two to obtain an open noise radius in the stacked Euclidean norm. A blank threshold means this witness gave zero. A midpoint gauge ≤ 1 independently establishes overlap of the outer sets. For the reported thresholds SNR = 20 log₁₀(b/ε), with b the larger of the two ideal gap response norms and ε a hard error bound. Ordinary measured SNR or a Gaussian standard deviation does not supply this guarantee.

## Output fields

- `pairs.csv` gives each wiring, contact floor and H-I pair, predicted RMS signals, largest possible outer radius in each class, midpoint gauge, and the sufficient noise and SNR thresholds. The series burden is the largest direct difference of mean film drops across the source and sink. The actual net terminal span also includes the contact and body response.
- `drift.csv` records the healthy shift, normalized contrasts, maximum terminal voltage difference, real current-voltage product with RMS phasors, peak group current, and largest predicted ellipsoid gauge for each sequence.
- `mesh.json` gives the mesh, minimum, median and maximum pad areas, and simulated volumes. The two endpoints for skull and deformation are ranges.

The study does not include outward rounding, a continuum discretization error bound, manufacturing tolerances, electronics noise calibration, drive compliance limits or human data.

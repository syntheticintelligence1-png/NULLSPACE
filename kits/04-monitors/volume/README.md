# Independent 3D forward experiment

The forward code only uses geometry, prescribed material profiles, contact footprints, specific impedances and an input resistor. It never loads an inverse table, fitted correction or trial field. This is a structured passive test specimen. The main sweep has ideal axial interfaces. The supplemental runs below include joint voids and finite silicon conduction.

## Reproduction

Run in a working copy with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. Keep assertions enabled.

~~~sh
python -B run.py
python -B check.py
python -B bridge.py
python -B constants.py
~~~

The fourth checks the constants in obstruction.md with rational arithmetic. The first command overwrites scans.npz and summary.json. The second directly assembles independent sparse systems and checks archived arrays. It writes independent.json. The third performs two-body tests and writes bridge.csv and bridge.json. Small floating differences depend on platform. The file obstruction.md proves the continuum depth ambiguity bounds and the exact mirror equivalence.

## Geometry, port conventions and numerical method

The body has unit square cross section and length 24. Two metal footprints on each end occupy x in [0,3/8] and [5/8,1] with y in [0,1]. They are ordered first-end force, first-end sense, last-end force, last-end sense. All exposed surfaces outside the masks are insulating. The seven axial lengths are (1,5,4,4,4,5,1). Caps have nominal resistivity 1/k, the remaining layers 1. The first coded fault replaces resistivity on [6,10] by 4. The second replaces [14,18] by 7. All reported quantities are normalized. For transverse width a and reference bulk resistivity ρ, the resistance unit is ρ/a and the specific contact impedance unit is ρa.

We discretize the complete electrode problem by cubic cell-centered finite volumes. The spacing h is 1/n with 24n cells along the axis. Bulk face conductance equals h times the harmonic mean conductivity. An electrode face has resistance (z+h/(2σ))/h² between metal and center, paying for both contact and half-cell. The unknown fluxes through different faces of one pad need not agree.

For axially layered materials a 2D discrete cosine transform on transverse cell centers diagonalizes the insulating path Laplacians. Eigenvalues in each direction are 4 sin²(πj/(2n)). Compute each slab's two-end Schur complement for each transverse mode by solving the remaining axial difference equation. With λ the sum of transverse eigenvalues and p intervals, the interior equation is (2+λ)uⱼ = uⱼ₋₁ + uⱼ₊₁. Its solutions give the endpoint interpolation ratios sinh((p−1)r)/sinh(pr) and sinh(r)/sinh(pr), with r = 2 asinh(√λ/2) and linear limits for λ=0. Slab interfaces use the original harmonic conductance. Eliminate interior ends and invert the remaining two-end map, fixing the sum of end means to zero. This solves the full 3D finite-volume equations without assembling all interior rows. The size counts are equivalent cell counts. There is no truncation of transverse modes.

Transverse controls use a different elimination. Transform only in x. In each y-dependent slab, form the y-path harmonic Laplacian and diagonalize it after scaling by the inverse square root of the axial conductance. Condense each mode along the axis, return to the y basis, then compose the slabs by block Schur complements. Finally impose the same zero-mean gauge.

Let K be the resulting end map plus diagonal metal-to-cell resistance and P the face indicators for all four electrodes. For specified balanced currents J solve Kq = PV and Pᵀq = J. Start with uniform-on-mask currents q₀ having the specified sums. On the subspace of zero sum on every contact, use projected GMRES preconditioned by the diagonal metal-to-cell resistance. The projection subtracts each contact mean. Recover terminal potentials by averaging Kq on each mask.

The two excitations are unit differential force and unit differential sense. The complex 2×2 matrix Z maps their amplitudes to voltage differences in that order. For unit force current and differential input resistance H = 100000, the loaded voltage is Y = Z₂₁/(1+Z₂₂/H). Required drive voltage is Z₁₁−Z₁₂Y/H. With drift, the two columns solve the same instantaneous linear system and compute the response to one drive with finite loading. Recording one column does not require a separate physical sense drive.

## Data dictionary

Each row in scans.npz includes n, k, label, variant, kind, mask (four IDs), z (four complex specific impedances), rho (seven relative resistivities), Z, open, loaded, compliance, err (maximum contact voltage residual), bal (maximum current residual) and steps (maximum GMRES iterations). The data contain no instrument noise beyond floating error. The consumer adds errors after selecting the measurement.

- Model labels 0, 1, 2, 3 denote nominal, first, second, both. The k values are 1, 3, 8, 8.7 and 28. Each variant shares the same contact draw and relative process factors across the material codes. The draws span two contact ranges, [0.001,1] or [0.1,100], each enforcing a 1000-fold ratio. Phases span −60° to zero. Variant 0 uses nominal values including the bench material 1.04/0.15 instead of 7 at k = 8.7 for the second fault. Variants 1–10 include process corners and contrasting masks. Remaining variants vary segment resistivities independently within ±5%.
- Mask 0 uses the full footprint. IDs 1–4 select individual quadrants. IDs 5–7 keep the low, high or central quarter in y. ID 8 keeps three quadrants. ID 9 keeps the two outer y quarters. ID 10 is a checkerboard and ID 11 the central y half. The smallest active footprint has area 3/32.
- All controls carry label −1. The three reference controls ref0, ref1, ref2 use the assigned design values. Their counterparts cancel, swap and twice are defined in obstruction.md. The extra control activates both coded windows to test a decoder restricted to at most one. Offband (kind offband) uses 2.5 in the first window. Controls use common symmetric masks and identical contact parameters.
- For transverse controls rho gives the base profile only. In mirrorLo and mirrorHi, respective y halves have resistivity 20 on [6,10]. In severe the portion y < 15/16 has resistivity 200 on [10,14]. In partial the portion y < 1/4 has resistivity 10 on that same interval. Rebuild these profiles with run.controls.

## Numerical checks

| n | FV cells | Model records | Controls |
|---:|---:|---:|---:|
| 16 | 98,304 | 1,280 | 60 |
| 32 | 786,432 | 1,280 | 60 |
| 64 | 6,291,456 | 240 | 60 |
| 128 | 50,331,648 | 20 | 0 |

The 3,000 rows include refinements. There are 1,280 model settings and 60 controls before refinement. Maximum model relative loaded changes were 0.000501, 0.000254 and 0.0000673 on successive refinements, rounded up. The transverse controls showed larger changes, up to 0.00288 on the first refinement and 0.00109 on the second. All comparisons use the finer value as reference. The maximum contact voltage residual was below 3.26 × 10⁻⁹ and the largest reciprocity discrepancy below 1.06 × 10⁻¹¹.

A monolithic sparse solve at 12,288 cells assembled every cell and all terminals for both an axial and a transverse case with and without a directly connected input resistor. Maximum absolute port discrepancy was below 6 × 10⁻¹⁰. Two different slab eliminations at up to 6,291,456 cells agreed within 8 × 10⁻¹⁰ on an axial example. These checks establish numerical consistency. They do not provide a validated discretization-error bound.

## Two-rail guard

For each of five k values add one n=64 process corner with both coded faults, +5% resistivities, quarter-area landings and four real z values all equal to 100. Pair each of the 2,820 ordinary model rows with another in its resolution and k group, then pair each added corner with an identical copy. Source rails have unit potential difference and each rail drives its own first-end force pad through 1000. Connect the two opposite force pads through a real bridge Rb. Leave the senses floating or retain the finite differential input on each specimen. The optional 10⁻⁷ leakage connects the source rails directly, in parallel with the entire path.

For each of 2,825 pairs per setting, solve four metal-node equations with independent 3D port impedances A and B. Check source current and bridge current against 1/(2000+A+B+Rb), then add leakage. The construction represents a bridge between terminals. It does not simulate an arbitrary interior conducting channel.

If |A| and |B| are at most 2250, then |A+B| ≤ 4500. For b = Rb+2000 > a = 4500 and |w| ≤ a one has Re(1/(b+w)) ≥ 1/(b+a). Multiply by |b+w|²(b+a) and use |w|² ≤ a² and (b−a)(a−Re w) ≥ 0. This proves the real-part bound even for complex contacts. At Rb = 10000 the observed minimum without parallel leakage was 6.09802 × 10⁻⁵ or larger against 1/16500. At Rb = 10⁸ the additional admittance is below 10⁻⁸. With real contacts an unknown parallel conductance of up to 10⁻⁷ can exactly mimic the weaker bridge in this one guard test.

## Additional three-dimensional solves

Run each command from this directory. The table-based consumer is outside this directory. See ../engine/audit.py and ../engine/bottleneck.py.

- **python -B extensions.py** runs 24 directly assembled finite-volume cases in extensions.csv. All have real z values 0.001, 0.03, 0.1 and 1 and quarter landings. The W problem uses one centered pillar in a square of side 10 widths. Each side has six extra graded cells in silicon. Conductivity is 100 S/m. The other two runs include the individual metal lengths and 18 separate Ni/SAC305/Ni bond sublayers. Nickel uses an assumed 0.070 Ω mm²/m and SAC305 uses 0.132. The joint case omits a 1/16 corner through each interior joint. The void rotates among corners. The two resolutions have 8 and 16 cells across the width. There are up to 150,528 active cells in the silicon case. No external routing is included.
- **python -B film.py** regenerates film.csv. The printed strip has width one, thickness 0.025, length 24, four layers of cells across the thickness and 16 or 32 across the width. It uses k=3. Its resistance unit is the base sheet resistance. Specific impedances use the same normalization by reference resistivity times width. Terminals 0 and 3 cover the first quarter of thickness on the assigned stripes and 1 and 2 use full stripes. The values in terminal order are 0.001, 0.1, 0.01, 1. The edge contacts would require separate fabrication.
- **python -B p1.py** regenerates the tetrahedral prism study in p1.csv. See p1.md. This independent finite-element code includes a consistent surface mass matrix for complex contacts.
- **python -B neck.py** uses the extended volume solver to replace W by Si inside a pillar. Both material limits and both volume meshes are used. Front and back remove five eighths of the width for four units at different depths. Split removes the same amount for two separated two-unit sections. Wide removes seven eighths for four units. Shift moves a five-eighths-wide cut in four one-eighth steps, creating a high-resistance detour. Small removes one eighth for one unit. Only the clean and small cases lack a severe restriction. Replacing material by silicon leaves a conductive path even where the metal does not percolate. The shift response exceeds the measurement range. The simulation records the computed unclipped transfer for audit.
- **python -B neck_p1.py** regenerates neck_p1.csv with an independent nonuniform tetrahedral mesh. See neck_p1.md for its variations. It includes mixed partial landings, 1000-fold complex contact spans and adverse material corners. 

The CAD describes the alloy build. Each of the micron and film calculations assumes access to the end faces. Mask scaling, lithographic fan-out, thermal behavior, nonlinear junctions and the performance of a populated stack have not been established.


# Independent 3D acoustic forward calculations

These programs solve a **scalar, lossy, linear pressure and velocity model** of a synthetic laminate on a finite square cross section. No inverse table, trial solution, certificate field or simulated healthy reference is imported. The numerical operator consists of 3D cell balances. It is distinct from the continuum formula used to bound a plane wave. All fields reported here precede instrument drift, measurement error and digital conversion.

No physical battery, coupled elastic shear wave, lateral bus structure, guided wave in a casing, nonlinear contact, or experimental transducer characterization is included. The lateral boundaries are rigid. Sidewall compliance and acoustic radiation outside the prescribed two face conditions require separate evidence. The 12 kHz port in particular is a local real load, not a free-field radiation model of a subwavelength face. The tests ask what the specified port equations predict.

## Reproduce

Run in a working copy with unoptimized Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. Each command regenerates the indicated outputs in this directory. Floating-point order and GMRES residuals may vary by system. The code sets common BLAS thread counts to one.

~~~sh
python -B run.py
python -B three.py
python -B modes.py
python -B airprobe.py
python -B direct.py
~~~

| Program | Main outputs |
|---|---|
| run.py | profiles_350000.csv, summary_350000.json |
| three.py | three_350000.csv, three_350000.json |
| modes.py | modes_350000.csv, modes_350000.json |
| airprobe.py | air_12000.csv, air_12000.json |
| direct.py | check_350000.json |

## Physical inputs

Each leaf is ordered from the L face at increasing axial position toward R. The side length is 10 mm. A bit in mask indicates a defect at the positive-to-Al interface of one leaf. Bit 0 belongs to the first leaf encountered from L. For example, mask 11 is leaves 1, 2, 4 and mask 13 is leaves 1, 3, 4. A PET film separates successive leaves. No PET follows the last Al sheet.

| Material | Thickness in µm | Density in kg/m³ | Speed in m/s | Loss parameter at 350 kHz |
| --- | ---: | ---: | ---: | ---: |
| Cu | 11.7 | 8940 | 4660 | 0.0005 ± 0.0005 |
| Anode | 85.2 | 1579 | 1625 | 0.035 ± 0.010 |
| Separator | 12.0 | 696 | 1605 | 0.035 ± 0.010 |
| Cathode | 75.6 | 2928 | 1447 | 0.035 ± 0.010 |
| Air, full gap only | 40.0 | 1.2 | 343 | 0.002 ± 0.001 |
| Al | 16.3 | 2700 | 6250 | 0.0005 ± 0.0005 |
| PET | 25.0 | 1400 | 2300 | 0.015 ± 0.005 |

Air loss at 12 kHz uses 0.025 ± 0.015 instead. The thickness uncertainty of the gap is ±5%, and each other layer has thickness uncertainty ±1%. For each material, impedance and slowness factors independently range over ±5% and ±1%. Density is reconstructed from the realized impedance and speed. Material parameters are uniform within each intact layer. The pressure-release patch cases have no added air film. They impose a different interface condition.

The function factors in cases.py specifies the reproducible parameter deviations. Variant 0 is central. Variants 1 and 2 choose all low and all high corners. Variants 3 and 4 give opposing combinations of changes. Variants 5 through 8 choose independent corner signs at each material and position from seed 885121 plus the variant. Variants 9 through 15 use uniform independent draws with the same seed rule. Each repeated measurement with the same variant shares that realization.

## Staggered finite volumes

The time convention is $\exp(+i\omega t)$. In a layer with density $\rho$, speed $c$ and loss $\eta$ solve

$$
-\nabla p=m\,v,\qquad -\nabla\cdot v=b\,p,\qquad
m=(i+\eta)\omega\rho,\quad b=(i+\eta)\omega/(\rho c^2).
$$

Pressure is cell-centered. Normal velocity is defined on each face, using the two adjacent half-cell inertances in series. At an outer port let $v_i$ denote inward velocity, $u$ incident pressure and $s$ outgoing pressure. Impose $p+Z_0v_i=2u$, so $s=p-u$. Both ports use $Z_0=1.5$ MRayl at 350 kHz or 410 Rayl at 12 kHz. The orthogonal grid has $n\times n$ transverse cells. A layer of thickness $d$ has $h\max(1,\operatorname{round}(d/(16\,\mu\mathrm m)))$ axial cells, where $h$ denotes refine in the CSV.

One axial cell of depth $\Delta$ has two normalized series half impedances $z=m\Delta/(2Z_0)$. The transverse nearest-neighbor negative Laplacian with no side flux has eigenvalues

$$
 \lambda_{ij}=\frac{4n^2}{W^2}\left[\sin^2\!\left(\frac{i\pi}{2n}\right)+
 \sin^2\!\left(\frac{j\pi}{2n}\right)\right],\quad 0\le i,j<n .
$$

Apply the orthonormal cosine transform on cell centers. Each pressure node now has normalized shunt $y=Z_0\Delta(b+\lambda_{ij}/m)$ from the integrated volume and lateral flux balances. Eliminating the center gives the two-face map from pressures to $Z_0$ times inward normal velocities,

$$
 \frac1{z(2+zy)}\begin{pmatrix}1+zy&-1\\-1&1+zy\end{pmatrix}.
$$

At a shared plane add the two incoming fluxes and eliminate its pressure. Binary doubling combines identical cells by repeated Schur complements. Independent strata are combined in physical order. Both external boundary equations are then applied simultaneously. This retains the full 3D finite-volume grid at each listed resolution, without replacing the discrete axial solution by a continuum transfer matrix. Cell counts measure the number of physical pressure unknowns before elimination. The code never materializes every unknown for large runs. It retains all $n^2$ transverse modes, including evanescent modes. A fully stratified body decouples those modes. The twin-patch cases couple them spatially.

## Localized defects

For the twin tests use two opposite 2 mm by 2 mm corners at the indicated interface. These are exactly the union of the lower-left and upper-right fifth-by-fifth squares of the cross section. Impose zero pressure on both sides of each patch. On the intact part impose continuity of pressure and of normal velocity. This models a pressure-release limit and does not give finite-gap gas dynamics or a validated constitutive model for every electrical debond.

Let the two condensed subdomains have symmetric matrices with upper triangles $(a,b,c)$ and $(d,e,f)$. Eliminate their external ports. For each mode the shared interface pressure $x$ would satisfy

$$
 Hx=q,\quad H=c-b^2/(1+a)+d-e^2/(1+f),\qquad
 q=-2bu_L/(1+a)-2eu_R/(1+f)
$$

on a fully bonded face. With a local release, allow a velocity jump supported on patch cells. For cosine transform $D$ and patch extension matrix $E$ solve

$$
 (E^\top D^\top H^{-1} D E)\gamma=-E^\top D^\top H^{-1}q,\qquad
 x=H^{-1}(q+DE\gamma).
$$

This is solved by GMRES on the patch degrees of freedom. The error column for split cases is the maximum of residual pressure on open pixels and normalized flux imbalance on intact pixels. For full bonding it is the largest cosine-mode residual of the two external equations divided by $n$. The power column is outgoing over incident integrated power, taking the larger value for paired drives. A complex receive aperture normalized by spatial mean can have projected magnitude larger than one. That is consistent with passivity of the unprojected fields.

## Observables and refinement

**profiles_350000.csv** and **three_350000.csv** use one active source at a time. The left and right complex entries are same-side reflections measured on the two independent drives. The transmitted field is not added. The complex projection is a mean of the field times the conjugate of the detector weight. Every source and receiver is separately normalized to mean one. The selected spatial profiles have independent signs and orientations for amplitude and phase tapers, including a 1/64 edge strip omission in selected variants. The rms column gives the largest deviation from the constant profile in RMS, across both drives and both weights. The aperture controls use a narrow off-center disk with phase tilt deliberately outside the 0.15 limit.

| Data | Rows | Max cells | Largest paired change by refinement |
| --- | ---: | ---: | --- |
| Four leaves, full-face gaps including no gap | 560 | 18,350,080 | 0.000918 on 64→128, 0.000318 on 128→256 |
| Four leaves, underfilled probes | 21 | ≤18,350,080 | 0.01310 on 64→128, 0.01279 on 128→256 |
| Four leaves, twin patches | 12 | 5,939,200 | 0.003192 on 40→80, 0.001983 on 80→160 |
| Three leaves, full-face gaps including no gap | 136 | 12,845,056 | 0.000901 on 64→128, 0.0000051 on 128→256 |

Changes are absolute complex magnitudes of the two reflections separately, taking the larger. Counts include refinements. The four-leaf full-face study uses all 16 masks and all 16 variants at 64 and 128 with variants 0–2 at 256. The three-leaf study uses all eight masks, variants 0–7 at 64 and 128 and variant 0 at 256. The four-leaf aperture controls use masks 0,1,2,4,8,5,15. The twin controls use masks 1,2,4,8. Both control sets use variant 0. For each three-grid sequence refine is 1, 2, 4 respectively.

**modes_350000.csv** uses four leaves and a spatially flat pressure drive with unit amplitude on the tx side. The measured mode of the outgoing pressure is given at both ports, for reflection and transmission from that same excitation. Mode $(i,j)$ has basis $\sqrt{(1+[i>0])(1+[j>0])}\cos(i\pi x/W)\cos(j\pi y/W)$ in the mean inner product. Use mask zero for the intact control or the one-hot masks for the patch interface. There are 120 pressure configurations, two incidences and five recorded modes per incidence. Grid sizes 40, 80, 160, 320 use refine 1, 2, 4, 8 and respectively 10, 10, 3, 1 material variants starting with 0. The largest grid has 47,513,600 cells. Successive largest coefficient changes are under 0.004767, 0.002963 and 0.001757. Maximum interface residual was below $2.37\cdot10^{-10}$.

**air_12000.csv** uses four leaves, masks 11 and 13, two drives, flat and spatially tapered input, grids 32, 64, 128 with refine 1, 2, 4 and all 16 variants. Each of the 384 rows gives averaged complex face pressures pL,pR and averaged velocities zvL,zvR multiplied by $Z_0$. Positive velocity points from L to R in both cases. The signs follow $Z_0v_L=u_L-s_L$ and $Z_0v_R=s_R-u_R$. The ratio column is the driven-face mean velocity divided by the opposite-face mean velocity. For left drive it is zvL/zvR, for right drive zvR/zvL. The columns vL_fluct and vR_fluct are RMS spatial fluctuations in the scaled velocity. The data retain a flat average on receive. For laterally homogeneous material and a local load this average is invariant to unit-mean input tapers, including the strip omissions used on some grids. In these solves the magnitude of the flat versus profiled ratio difference was below $3.69\cdot10^{-15}$. The largest grid had 4,390,912 cells. Maximum ratio changes under refinement were below $4.33\cdot10^{-6}$ and $1.09\cdot10^{-6}$. The left-drive nominal 128-grid ratios were $-1.806607+0.048663i$ and $-0.924802+0.005111i$. Across all tested variants and refinements the left-drive real parts ranged over [−1.89046,−1.70870] and [−0.98224,−0.84660]. These are sampled ranges.

## Whole-system numerical checks

The separate direct.py code assembles all 3D cell pressures without a cosine transform or slab reduction. It integrates the interior edge fluxes, the surface drive through half a cell, local reaction and the pressure-release faces. Independent complex pressures excite both ends in the same solve. Sparse LU and two steps of residual refinement give the full pressure fields. The six 350 kHz checks use 5,800 to 12,200 cells. Full outgoing face maps at both ports agree with the modal implementation within $1.82\cdot10^{-11}$. The real power discrepancy is below $2.35\cdot10^{-14}$ relative and the largest normalized cell imbalance below $3.82\cdot10^{-14}$. The direct and transformed codes implement the same discrete equations. This checks algebra and implementation, while grid refinement tests numerical sensitivity. None of these comparisons is a verified continuum discretization-error bound.


## Additional campaigns

Run `python -B heat.py` for the alternative gas constitutive model. A separate discretized heat equation on 16h cells with a cell-centered Dirichlet ghost treatment produces the mean temperature response. Its effective compressibility enters the 3D volume operator. In heat.csv at 12000 Hz the left field is the complex axial mean velocity ratio and right is unused. At 350000 Hz both columns contain same-side reflections. The maximum reported changes between successive overlapping grids are in heat.json. This evaluates the specified effective compliance law independently of the analytic expression. It omits feedback from local fluid dynamics into the thermal problem.

Run `python -B nulls.py` for the centered rectangle. It spans x = 4–6 mm and y = 3–7 mm, exactly 8% of the active square at each of the three grids. Its measured odd mode is zero by symmetry. The file also records the (2,0) coefficients for the even-mode test. The projected data assume the prescribed acoustic characteristic reference at the two ends. A physical water guide would require calibration as described in the instrument notes.


# Alloy selection, joint limits and a silicon substrate calculation

**Proposed physical qualification at 20 °C.** The package contains drawing limits and conditional calculations. It has no measured joint data, supplier commitments or production acceptance statistics. Run `python -B budgets.py` for exact rational checks behind the rounded numbers in `budgets.txt`. No third-party packages are needed.

## 1. Material schedule for one four-terminal bench pillar

Axial coordinate z runs between two 2 mm × 2 mm end faces. The same drawing serves four builds. The index A switches the first 8 mm window between normal stock and 430. B switches the second between normal and Nikrothal 40. These substitutions emulate two **specified excess resistances**. Real faults can exhibit different resistance changes, including the same change at different depths.

| z allocation (mm) | Piece | Count | Length per metal piece before plating (mm) | Stock resistivity, Ω mm²/m |
| --- | --- | ---: | ---: | ---: |
| 0–2 and 46–48 | Soft Cu-ETP, C11000 | 2 | 2.0000 | 1/58 reference |
| 2–12 and 36–46 | Cuprothal 15 or qualified CuNi10, C70700 | 2 | 9.9535 | 0.150 |
| 12–20 | A window, CuNi10 or AISI 430 | 1 | 7.9690 | 0.150 or 0.600 |
| 20–28 | CuNi10 | 1 | 7.9690 | 0.150 |
| 28–36 | B window, CuNi10 or Nikrothal 40 | 1 | 7.9690 | 0.150 or 1.040 |
| Six interfaces | Proposed 3 µm Ni each side with 25 µm SAC305 between | 6 | 0.0310 total per joint | SAC305 nominal 0.132 |

The raw lengths plus the six finished joints total 48.0000 mm. Each outer joint is assigned to its CuNi spacer. Half of every inner joint is charged to each neighbor. The first and last 2 mm are copper including the bare outer contact face. The split electrical footprints on each end are 0.750 mm × 2.000 mm separated by a 0.500 mm insulating gap in the contact fixture. The copper underneath is continuous. The boundary calculation treats the uncontacted part of each face as insulated. Avoid a second metal film across the contacts.

**Nominal conversion.** One dimensionless unit is 75 µΩ. The core-to-cap resistivity ratio is 8.70. The 8 mm slot targets are 300, 1200 and 2100 µΩ for normal, A and B. The B decoder uses 1.050 Ω mm²/m to give an exact 7× ratio. The 1.040 grade lies 0.9524% low. The budget below absorbs the difference. The ideal full-column targets before spreading are 1.667241, 2.567241, 3.467241 and 4.367241 mΩ in order 00, A, B, AB.

### Purchasing and manufacture

1. Request traceable 3.2 mm or larger round CuNi10 wire, 2.5 mm starting sheet or strip for 430 and Nikrothal 40, and oversize soft copper stock. Cut oversize prismatic blanks. Wire EDM or grind the wire flats, then remove disturbed material and lap. Avoid a lateral step between grades. The cited catalogues support grades and stock forms. Cut lengths, minimum orders, lead times and local stock need a quotation.
2. Prepare parallel, flat butt faces. A candidate build uses selective Ni on the joining faces, a SAC305 preform, a non-wetting alignment fixture, and simultaneous supplier-qualified reflow. Qualify surface activation, oxide removal, coating adhesion, preform flow, post-cleaning and bond heat treatment on witness joints. The NiCr process in particular needs a wetting trial. Nickel on stainless steel is a documented soldering option [6]. The dimensions above are a proposed **finished** bond stack. Intermetallic growth, squeeze-out and diffusion change the stack. Measure final geometry and effective through-resistance. A loose press fit has no standing in this model.
3. Finish the four sidewalls together. Prevent solder fillets, plating or grinding swarf from bypassing any segment. Protect the outer copper end faces during assembly. Post-lap and inspect them for planarity. The cap dimensions refer to their **remaining** metal thickness after finishing. Add sacrificial stock before finishing. Track the identity of each buried window from the fixture, independently of its electrical measurement.
4. Target a straight, constant rectangular cross-section. Each finished width is 2.000 ± 0.005 mm, each metal length in the table is held within ±0.010 mm, and each joint within 31 ± 5 µm. Also require overall length 48.000 ± 0.025 mm. Select pieces or finish stock to meet all limits simultaneously. Record actual boundary positions and both widths. Only the measured slot, with its tolerance, is a physical location. Averages of face widths alone do not certify the constant-section assumption. Taper and rounded or necked sides require a separate geometric bound. Check the end redistribution bound with actual cap depth, cross section and pad coverage.
5. Qualify material properties at operating temperature, including self-heating, by traceable four-terminal length-series witness measurements after the same thermal cycle. Screen actual local resistivity within ±2% of the grade value above including measurement uncertainty. C70700 vendor nominal tolerance alone is wider [2]. Use settled current reversal to measure and bound thermoelectric offsets. AISI 430 is ferritic. At finite frequency, inductive, magnetic and time-varying thermal effects require their own error allowance.
6. Use companion sections, void imaging and joint-only resistance witnesses to qualify the bond process. Record section preparation, thickness, wetting and composition of the intermetallic layers. An isolated witness, an X-ray average or a nominal solder resistivity cannot establish a pointwise bound on every through-column in a particular unit. Until the process and the bounds are independently established, report an unqualified prototype. Use no healthy measurement of that unit in the decoder.

## 2. Error budget including missing joint area

Use real scalar bulk conductivity, insulating sidewalls, and homogeneous Cu end sections. In each core metal the ±2% material bound may vary arbitrarily in three dimensions. Each of the four core-to-core bonds needs a through-connected set of straight normal columns covering at least **92%** of the rectangular face. The two Cu-to-core bonds require full coverage under this calculation. On every good column require the thickness integral of resistivity through the whole bond including all metallization and transitions to be at most **7.90 µΩ mm²**. Perfectly bonded layers are assumed wherever a current crosses an interface. The model allows insulating missing columns or finite conducting material elsewhere, with no external bypass. As a scale check, 25 µm of bulk SAC305 alone gives 3.30 µΩ mm². The balance must pay for all other layers and effects. These are engineering requirements.

The following variational argument bounds both mixing in a heterogeneous core and joint crowding. Let $H$ and $A$ denote a lower and upper one-dimensional resistance trial. For a fully connected core of area $S$, choose an axial potential with slope $1/\int_S\sigma\,dS$ and a uniform axial unit current $1/S$. Their contributions are

$$
 H=\int \frac{dz}{\int_S\sigma\,dS},\qquad
 A=\int \frac{\int_S\sigma^{-1}\,dS}{S^2}\,dz,\qquad H\le A .
$$

Alternatively use the minimum resistivity in each metal for the lower calculation and the maximum resistivity for the upper. Use the actual homogeneous Cu values in the end sections. Set the lower potential constant across each joint. Then the lower resistance ignores its nonnegative cost. The upper trial current runs axially, uniformly on the good columns and zero elsewhere in that joint. For missing fraction $p$ the joint energy is bounded by $7.90/[S(1-p)]$ µΩ with $S$ in mm². This is at most $2/(1-p)$ µΩ.

**How current reaches the good columns.** Put a collar of depth $d=1$ mm in each adjoining core metal at the four interior joints. Collars have disjoint interiors. For the normalized good-set density $w=\mathbf{1}_{\rm good}/(1-p)$ set $f=(w-1)/S$ on the interface, with sign chosen for outward current. Then $\int f=0$ and $\int f^2=p/[S(1-p)]$. Solve $-\Delta\psi=f$ with homogeneous Neumann boundary condition and zero mean on the rectangle. At inward distance $t$ add

$$
    (\nabla\psi/d,\,-(1-t/d)f)
$$

to the uniform current. Divergence vanishes. Normal components match the desired face current and vanish for the correction on the other faces. The uniform axial cross term integrates to zero when the energy is bounded using the constant **maximum** metal resistivity. If $b$ is the larger side, the first nonzero rectangular Neumann eigenvalue is $\pi^2/b^2$. The extra cost is at most the resistance of the same metal with length

$$
 \ell_{\rm extra}=\frac{p}{1-p}\left(\frac d3+\frac{b^2}{\pi^2d}\right).
$$

The code replaces $\pi^2$ by 9 and uses $b\le2.005$ mm. A spacer pays for one such collar, an inner piece for two. Neither outer joint needs a collar. Every inner piece also pays half the cost of each adjacent bond. This yields the worst-case gates below, rounded outwards from the rational calculation. Lower bounds use zero joint cost.

| Piece | Target µΩ | Lower µΩ | Upper µΩ with 8% missing at inner joints |
| --- | ---: | ---: | ---: |
| Cap | 8.62069 | 8.364 | 8.882 |
| Spacer | 375 | 363.603 | 388.711 |
| Normal window | 300 | 291.036 | 314.118 |
| A insert | 1200 | 1164.144 | 1249.947 |
| B insert | 2100 | 2017.851 | 2164.981 |

Each trial lies inside its slot's ±5% gate. The proof requires a through-column mask, which is stricter than a limit on total void volume. This tolerance concerns the coded electrical state. It does not detect the admitted voids.

### Why the complex-contact bound still works

Use the common and opposing test currents $d=(i+q)/2$ and $t=(i-q)/2$ of the endbound folder. The core and joint trials constructed above carry one unit for $d$ and zero for $t$. Their interface fluxes at the copper caps remain uniform. The cap corrections have zero mean axial component on each cross-section and hence no cross term there. Even in the presence of internal bond crowding the basic polarized disks therefore have real diameters

$$
 B(d,d)\in\mathcal{D}[H,A+2.912/k],\qquad B(t,t)\in\mathcal{D}[0,3.584/k].
$$

Here $\mathcal{D}[l,u]$ is the closed complex disk with diameter $[l,u]$, all resistances use units of 75 µΩ, and $k=8.70$ for this bench specimen. By reciprocity $M=B(d,d)-B(t,t)$, giving $M\in\mathcal{D}[H-3.584/k,A+2.912/k]$. Thus $|M|\le A+2.912/k$ when both real endpoints are positive. The latter bound pays for multiplicative current error. The nominal scalar need not equal the heterogeneous four-terminal transfer.

**Dimension allowance in this basic disk.** Require each actual contact area to cover at least 3/32 of the measured full end face, inside its assigned stripe. A conservative minimum area is 0.377 mm² at the largest width. Relative to 2 mm, both cap sides lie in $[0.9975,1.0025]$ and depth is at least 0.995. The first nonconstant transverse Neumann frequency is at least $\pi/1.0025$. The energy per squared surface density of the harmonic flux correction is bounded by

$$
 \frac{1.0025}{\pi}\coth(\pi\,0.995/1.0025)<0.321 .
$$

Indeed $\pi>3.14$ and the hyperbolic cotangent is below 1.005 by its exponential formula. Multiplying by the worst screened Cu resistivity factor and reciprocal normalized area gives $0.321\times1.02/0.9975^2<0.336$. For the two disjoint normalized densities $f,g$ with unit integrals, subtracting the uniform axial density from $(f+g)/2$ gives squared norm at most $13/(3S)$, while $(f-g)/2$ has squared norm at most $16/(3S)$. Here $S$ is the normalized area. The two ends therefore cost at most $2(0.336)(13/3)/k$ and $2(0.336)(16/3)/k$, as used above. A single pair costs at most $2(0.336)(29/3)/k=6.496/k$. For a fixed **absolute** floor of 0.375 mm² per pad the density estimates can instead use $16/3-1/1.0025^2$ for the common pair, $16/3$ for the opposing pair and $32/3-1/1.0025^2$ for either individual pair. These include the area factor in normalized coordinates. Multiplying by $2(0.321)(1.02)$ still gives at most the respective coefficients 2.912, 3.584 and 6.496. Use the corresponding actual area in any check on direct series resistance. These conservative bounds use only disjointness and the area floor. The sharper square-cap calculation elsewhere does not automatically extend to dimensional errors. All acceptance gates must include metrology uncertainty.

## 3. How much leakage into silicon can the theorem absorb?

This is a separate design calculation for **one active square pillar** with electrically floating neighbors. A 2 µm side, 44 µm W portion plus two 2 µm copper caps, and 20 µm pitch give the intended order of magnitude. The OSTI paper [7] reports tungsten TSVs around 2 µm diameter with 20 µm pitch and depths approaching 45–50 µm. Its Fig. 5 shows 1.9 µm × 40 µm. Liner dimensions, taper and actual W film resistivity matter. The square model and split terminals would require lithographic patterning and position-qualified fan-out. The source does not demonstrate that design.

| Reference | Resistivity (Ω m) | Ratio to Cu at 58 MS/m |
| --- | ---: | ---: |
| Soft Cu | $10^{-6}/58$ | 1 |
| Bulk-scale W [8] | $54\times10^{-9}$ | 3.132 |
| SAC305 [5] | $132\times10^{-9}$ | 7.656 |
| Si wafer, 1–10 Ω cm [9] | 0.01–0.10 | 580,000–5,800,000 |

A SAC305 ratio illustrates a material scale. A solder bump has different geometry. The W axial multiplier regions here are specified test perturbations, without a claim about the morphology or frequency of production defects.

Use lengths in units of pillar width $a$, resistance in units $\rho_W/a$ and conductivity relative to W. Assume real isotropic bulk. The pillar spans $0\le z\le24$. The medium outside it in the collar has conductivity at most $100$ S/m, no higher-conductivity redistribution layers, no current injection there and no neighbor electrodes within the collar. Thinner insulating layers can only reduce the trial energy. Every other electrode is independently floating, with zero prescribed net current. The two ends are external boundaries.

The upper trial sends zero current into the surrounding material, retaining the previous upper bound. Give the potential trial an axial profile $v(z)$ centered to have zero mean in z. Continue it outside the pillar by $g(r)v(z)$ where $r$ is distance to the square in the maximum norm and $g(r)=\max(1-r/2,0)$. It vanishes at the outer edge of the collar. The side traces match. This is a conforming trial potential. The increase in energy subtracts at most $P$ from the lower bound. With shell area derivative $4+8r$ and $|\nabla r|=1$ almost everywhere,

$$
 P\le 100\rho_W\left[\frac{16}{3}\int_0^{24}|v'|^2\,dz+6\int_0^{24}|v|^2\,dz\right].
$$

Indeed the transverse integrals of $g^2$ and $|\nabla g|^2$ give $16/3$ and $6$. To bound the variance, use $\int |v|^2=(1/48)\int\int |v(z)-v(t)|^2\,dt\,dz$. All slopes have the same sign. Replacing the magnitude of every slope by its pointwise upper bound increases both terms. This argument requires a **pointwise** bound in the stated layers, stronger than integrated limits. It works with the same axial trial for heterogeneous core metal.

The exact script uses slopes bounded by 1.05 times $[1/3.132,1,w_A,1,w_B,1,1/3.132]$ on lengths $[1,5,4,4,4,5,1]$. Here $w_A$ is 1 or 4, and $w_B$ is 1 or 7. The respective upward bounds for $P$ are 0.04130, 0.12122, 0.25143 and 0.38621 in order 00, A, B, AB. It is sufficient to replace $H$ by $H-P$ in the basic polarized calculation, now with $k=3.132$ and normalized W units. The resulting real-part interval is $[H-P-3.584/k,A+2.912/k]$. The opposing lower trial is zero. The additional finite-volume test in ../volume/extensions.py solves one centered pillar in a conducting silicon box. Simultaneous currents in neighbors, common grounded terminals on these neighbors, or nearby metal traces need a new bound. This is a trial-field calculation for a scalar conduction model. It cannot establish junction isolation or nonlinear semiconductor behavior.

## Sources and use limits

These sources support the respective material values, examples and process options. The budgets above are proposed acceptance specifications.

1. [Aurubis, Cu-ETP PNA 211](https://www.aurubis.com/dam/jcr%3A46190e64-c82a-4f86-b990-a0870243bbe8/PNA%20211_Cu-ETP_C11000-E.N-%5BRP%5D.pdf), p. 1. The ≥58 MS/m figure is for soft material. The manufacturer also flags joining limitations related to oxygen content.
2. [Kanthal, Cuprothal 15](https://www.kanthal.com/products/datasheets/material-datasheets/wire/resistance-heating-wire-and-resistance-wire/cuprothal-15/), [Deutsche Nickel, CuNi10](https://www.deutsche-nickel.de/fileadmin/user_upload/download/Datenblaetter_deutsch/Deutsche-Nickel-GmbH-Technisches-Datenblatt-CuNi10.pdf) and [Tokyo Resistance Wire catalogue](https://tokyo-resistance-wire.com/assets/pdf/all-spec-en.pdf#page=61), CN15 wire sizes. The Deutsche Nickel specification permits ±5% resistivity. Check actual lots against the proposed tighter incoming gate.
3. [Trinox, AISI 430](https://www.trinoxmetal.com/wp-content/uploads/2023/09/DC_430.pdf), pp. 2–3. Nominal 20 °C value and product range.
4. [Kanthal, Nikrothal 40 strip](https://www.kanthal.com/en/products/datasheets/material-datasheets/strip/nikrothal-40/) and [standard strip dimensions](https://www.kanthal.com/en/knowledge-hub/heating-material-knowledge/dimensions-and-properties2/strip/), Nikrothal 40 table.
5. [Indium Corporation, Indalloy 256 SAC305](https://documents.indium.com/qdynamo/download.php?docid=5418) and [preform alloy and thickness information](https://www.indium.com/products/solder-preforms/preform-alloys/). Bulk resistivity and preform tolerances. Confirm the actual 2 mm square preform order with a supplier.
6. [Indium Corporation, soldering to stainless steel](https://www.indium.com/blog/soldering-to-stainless-steel/). Surface preparation and plating choices.
7. [Front End of Line Integration of High Spatial Density Electrically Isolated Metallized Through Silicon Vias](https://www.osti.gov/servlets/purl/1141369). Process, dimensions and microscopy.
8. [Goodfellow, tungsten foil](https://www.goodfellow.com/usa/tungsten-foil-light-tight-group). Reference resistivity 5.4 µΩ cm at 20 °C. Deposited W must be characterized independently.
9. [UniversityWafer, P-type silicon](https://www.universitywafer.com/100mm-p-b-100-ssp-1-10-ohm-cm-500-micron-prime-grade.html). Example substrate resistivity range. A commercial bare wafer gives no guarantee about a processed device.

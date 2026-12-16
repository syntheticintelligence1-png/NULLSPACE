# What four external contacts can establish on a battery laminate

A separately addressed 10 mm square laminate witness permits a rigorous **exclusion of an intact response** for certain large buried collector debonds. The construction uses a small-signal, frozen-concentration, passive two-potential model. It cannot establish that a compatible reading is intact. In fact an intact tile and a tile with two completely blocking 2 × 2 mm regions have a common scalar record even at zero noise. No experimental cell has been characterized here.

The four pads land on the **two outer collector faces**, two per face. The insulating sides, access to both faces and absence of lateral connections to neighboring tiles are important. These conditions suit a dedicated witness or isolated test segment. They do not describe the exterior of an assembled electric vehicle battery. There is no requirement to create a physical short or to open a cell. All failures and electrical acquisitions here are simulated.

## 1. The observable and the signal budget

Use one balanced differential drive across the outer Cu and Al collectors. A separate passive pair spans the same two collectors. The datum is the in-phase voltage of the passive pair divided by delivered current. Require one fixed linear operator during that acquisition. Contact positions and complex passive specific impedances can otherwise vary arbitrarily from one measurement to the next. Each of the four disjoint pad footprints must occupy at least 25% of its own face. The specific impedance is constant over an individual pad. Any release of these conditions requires a new bound.

The actual observation $y$ is required to satisfy

$$
|y-T|\le \epsilon |T| + 0.050\ \Omega,\qquad
\epsilon=10^{-\mathrm{dB}/20}.
$$

Here $T$ is the real part of the unloaded passive transfer. This scalar budget after referencing differs from an aggregate multi-terminal SNR. For a 40 dB budget the intact upper reading is below 58.487 Ω and the 2.5 mm edge-stripe lower reading exceeds 58.723 Ω. A 58.60 Ω cut separates this binary pair. For general use the script reports only that the reading is outside or compatible with the intact envelope, or abstains if a condition fails. Compatibility includes defects.

| Family | Bound on $T$ in Ω | Guaranteed exclusion of intact |
| --- | ---: | --- |
| Intact under the full tolerances below | 47.05887 to 57.85814 | N/A |
| Positive bond blocks a full 2.5 mm wide edge stripe | ≥59.36700 | 40 dB |
| Positive bond blocks any 5.5 mm axis-aligned square inside the tile | ≥60.47481 | 40 dB |
| Remaining bonded fraction ≤1/10, arbitrary pattern | ≥58.21581 | 60 dB |
| Remaining bonded fraction ≤1/12, arbitrary pattern | ≥60.67262 | 40 dB |

The contact geometry and thicknesses are external restrictions on the family. A positive result identifies an incompatible tile. It does not identify the cause, the exact shape, the depth among several repeated units or whether all other parts are healthy.

## 2. Physical model and sources

Use SI units throughout. The table gives nominal magnitudes in the idealized laminate. The electrodes have both electronic potential $u_s$ and ionic potential $u_e$. The other layers have one potential.

| Layer from negative to positive | Thickness µm | Electronic S/m | Ionic S/m | Interphase transfer S/m³ |
| --- | ---: | ---: | ---: | ---: |
| Cu | 11.7 | 60,000,000 | — | — |
| Porous negative | 85.2 | 215 | 0.0168 | 4,410,000 |
| Separator | 12.0 | — | 0.1363 | — |
| Porous positive | 75.6 | 0.18 | 0.0665 | 41,670,000 |
| Al | 16.3 | 30,000,000 | — | — |

The nominal areal resistances of the negative and positive collector bonds are respectively $r_- = 2\times10^{-6}$ and $r_+=1.5\times10^{-4}$ Ω m². These are illustrative values of a plausible order. The combination is **not a fitted model of a particular product**.

* [Chen et al., J. Electrochem. Soc. 167, 080534 (2020)](https://doi.org/10.1149/1945-7111/ab9050) and [author manuscript](https://pure-oai.bham.ac.uk/ws/files/96660426/Chen_2020_J._Electrochem._Soc._167_080534.pdf). Use the LG M50 geometrical and solid conductivity data, plus Eq. 24 at 1 M. Bulk electrolyte conductivity 0.9487 S/m times porosity raised to the corresponding Bruggeman exponent gives the indicated rounded ionic values. Negative, separator and positive porosities are 0.25, 0.47 and 0.335 with exponents 2.91, 2.57 and 2.43. As a reference scale for frozen linear kinetics, use $g=(3\epsilon_s/R_s)j_0 F/(RT)$ with 25 °C half-cell exchange densities from Table VI of 0.295 and 2.8 A/m², solid fractions 0.75 and 0.665 and radii 5.86 and 5.22 μm. A real EIS model also needs the dynamical state and frequency-dependent response.
* [Tranter et al., J. Electrochem. Soc. 167, 110538 (2020), Table II](https://doi.org/10.1149/1945-7111/aba44b). Use the modeled Cu and Al conductivities.
* [Hioki RM2610 technical note, tables of positive and negative electrode sheets](https://www.battery-measurement-hioki.com/wp-content/uploads/2021/07/RM2610_technote_en.pdf). The positive and negative interface averages in those examples were 1.504 and 0.02015 Ω cm². The positive example was lithium cobalt oxide, a different chemistry. These numbers motivate the scale only. The assumed uncertainty ranges below require independent measurement on the target construction. They are not process capability claims.
* [Pritzl et al., J. Electrochem. Soc. 166, A582 (2019)](https://doi.org/10.1149/2.0451904jes) discuss an example of contact resistance between a cathode and its current collector. Electrode–collector contact, interphase kinetics and external probe contact are distinct effects.

Each layer has a spatially uniform thickness factor in $[0.95,1.05]$. Nominal scalar coefficients $a_0$ in the table may vary pointwise with

$$
\Re a\ge 0.95 a_0,\qquad |a|^2\le 1.05 a_0\Re a .
$$

This includes independent real ±5% variations and a restricted passive complex sector. The intact bonds use the same inequalities with 0.80 and 1.20 and $a_0=1/r_\pm$. A blocked portion of the positive bond has zero conductance or $|a|^2\le 0.001 a_0\Re a$ with positive real part. The intact bounds hold on the rest. Unbounded **external** passive contact drift is admissible under the instrumentation guards below. Internal kinetics, SEI and unmodeled parasitics require their own bounds. Purely capacitive bypass across an open gap is excluded from this coefficient condition. No assumption about solid-state cell chemistry follows.

The weak form includes the volume energy terms $a|\nabla u|^2$ for each conducting phase, $g|u_s-u_e|^2$ in each porous layer and $a|u_s-u_{cc}|^2$ on collector bonds. The ionic potential is continuous across the separator joins. Electronic current cannot penetrate the separator. All other interfaces have the natural no-flux conditions unless specified. The complex bilinear problem uses the conjugated test field and the scalar coefficients just defined. Work modulo an additive potential and assume solvability. A completely broken pathway may invalidate current delivery and trigger abstention.

## 3. Polarizing in the collectors

Write $i$ for the force dipole and $q$ for the sense dipole in the same direction. For the *same instantaneous pad configuration*, let $M$ be the terminal map after subtracting the diagonal series terms $z_e I_e/|E_e|$. Its voltage components are pad means. Eliminating the terminals adds a nonnegative-real-part penalty $z_e^{-1}\int_{E_e}|u-\bar u_e|^2$ to the weak form, where $\bar u_e$ denotes the pad average. Zero impedance constrains the trace to be constant instead. Reciprocity makes $M$ complex symmetric by using the two solutions as unconjugated tests in the symmetric bilinear form. Any constant gauge vanishes on balanced currents.

Define $R(d)=\Re(d^T M d)$ for a real current vector. Put $p=(i+q)/2$ and $m=(i-q)/2$. Since the real experiment uses disjoint pads,

$$
T=\Re(q^TM i)= R(p)-R(m).
$$

The hypothetical currents $p,m$ need never be physically driven. In particular the proof does not require reciprocity across two different contact histories. For any trial potentials $v$ constant on each pad and equilibrated trial phase and interface currents $j$ matching uniform normal flux on the pads,

$$
\frac{|\ell_d(v)|^2}{\sum\int (|a|^2/\Re a)|Dv|^2}
\ \le R(d) \le\
\sum\int |j|^2/(\Re a).
$$

Here $\ell_d$ sums pad means weighted by $d$, and $D$ means a spatial gradient or a potential jump according to the term. Zero coefficients contribute zero and require zero trial current there. For the first inequality use the trial as a test in the weak equation. Its pad penalty is zero. Weighted Cauchy–Schwarz and the real part of the solution-tested equation give the result. For the second, equilibrium gives $\ell_d(u)=\sum\int j Du$. Apply the reciprocal weighted Cauchy–Schwarz inequality and $R(d)\le|\ell_d(u)|$. These bounds do not require pointwise estimates on the unknown potential.

Let $W=0.01$ m, $A=W^2$, $t_c$ the actual foil thickness and $s_c$ a conductivity lower bound. The following sums use upper bounds term by term over the thickness ranges, replacing $\pi^2$ by 9.

$$
S=\sum_c\frac{t_c/3+W^2/(\pi^2 t_c)}{s_c A}\le0.000427149\ \Omega,\qquad
V=\sum_c\frac{t_c}{s_c A}\le 8.161\times10^{-9}\ \Omega.
$$

A zero-mean face flux density $f$ can be extinguished across a foil by interpolating the normal flux linearly to zero and adding lateral flux $\pm\nabla\psi/t_c$, with the sign chosen to cancel divergence, $-\Delta\psi=f$ and homogeneous Neumann conditions on the square. The cosine expansion gives $\|\nabla\psi\|\le W\|f\|/\pi$. Thus its energy is at most $(t_c/3+W^2/(\pi^2t_c))\|f\|^2/s_c$.

For $m$ each outer face carries total zero and squared density integral at most $2/A$. Hence $0\le R(m)\le2S$ independently of any interior fault. For $p$ each face carries total magnitude one and deviation from uniform flux of squared integral at most $1/A$. Feed that deviation only through the foil. The uniform part costs $V$ with zero cross term, and the deviation costs at most $S$.

## 4. Through-thickness bounds and a spatially localized trial

Normalize each electrode's axial coordinate from its collector to the separator. Write $s,k,g$ for its solid, ionic and kinetic coefficients. A unit areal current can be split into solid fraction $P(z)$, ionic fraction $1-P(z)$ and exchange $-P'(z)$. Impose $P(0)=1,P(t)=0$. Its areal resistance upper trial is

$$
\int_0^t\left(P^2/s+(1-P)^2/k+(P')^2/g\right)\,dz .
$$

The lower trial maximizes $2(v_s(0)-v_e(t))-\int(s|v_s'|^2+k|v_e'|^2+g|v_s-v_e|^2)$ over continuous piecewise-linear fields. Both trials use 24 intervals and exact rational linear algebra. The dual maximizer has drop equal to energy since its discrete system is $Kv=b$ and $v^TKv=b^Tv$. Concatenate the two electrodes with separator resistance $t_\mathrm{sep}/k_\mathrm{sep}$. The computed nominal core bounds divided by $A$ are 50.613381 and 50.628404 Ω, rounded outward.

For thickness factor $b$, a vertical gradient coefficient on the nominal interval becomes $a/b$ and an exchange coefficient becomes $ba$. For the upper current trial, separate the nominal transport and exchange costs $O$ and $X$. The worst cost is at most $(bO + X/b)/0.95$. This convex function takes its maximum at an endpoint. The script checks both endpoint inequalities $bO+X/b\le1.05(O+X)$ separately for the two computed fields. Bounding exchange in isolation by the same factor would be invalid. For the lower potential trial all vertical and jump coefficients are bounded in the dual energy by $1.05/0.95$ times nominal. Scale the trial potentials down by $0.95/1.05$. This gives a core range of 45.793059 to 55.957709 Ω. Include the bonds in series, subtract $2S$ at the lower end and add $V+S$ at the upper end. If at most a fraction $f$ of the positive bond remains, a constant potential jump across that interface sees at most $(1.2f+0.001(1-f))/r_+$ in average dual conductance. The lower trial therefore uses positive bond resistance $r_+/(A(1.2f+0.001(1-f)))$. This works without any shape information.

### Why a spatially concentrated flaw needs less area

Set the negative collector potential to zero and the positive one to one. Use the scaled and concatenated 1D dual trial including the two most conductive permitted bonds. Normalize it to unit voltage. Write $u_j(z)$ for each interior field on the nominal thickness. The nominal upper estimate on its vertical and interface energy per unit area is $1/R_0$ with $R_0 = 0.00470597256826\ldots$ Ω m². The trial has all nodal values in $[0,1]$. The script integrates the squared interpolants exactly to obtain

$$
B=1.05^2\sum_{j}\sigma_{j,0}\int u_j^2\,dz <1.93411\times10^{-5}\ \mathrm S.
$$

Here $j$ ranges over all ionic and solid conduction fields except the two metallic collectors. Multiply all interior potentials by $(1-\chi(x,y))$, leaving the collectors fixed. Require $0\le\chi\le1$ supported in a known subset $D$ of the blocked region. The positive bond inside $D$ has jump at most one and dual conductance at most $0.001/r_+$. The remaining vertical, interface and kinetic terms are controlled by $(1-\chi)^2$. Spatial scalar coefficients preclude a cross term between vertical and lateral gradients. Thus

$$
T\ge\left[\frac{\int (1-\chi)^2\,dA}{R_0}
+B\int|\nabla\chi|^2\,dA+\frac{0.001|D|}{r_+}\right]^{-1}-2S .
$$

On a stripe of width $w$ along an edge take $\chi=1$ until a final linear taper of length $r$ to zero. The two integrals are $A-wW+rW/3$ and $W/r$. On a square of side $w$, multiply two one-dimensional plateaus tapered at both ends. The integrals are $A-2(w-r)^2+(w-4r/3)^2$ and $4(w-4r/3)/r$. These choices give the first two exclusions in the table with $r=$ 520 and 530 μm. A flaw containing one such patch admits the same trial. One does not have to know its position to apply the exclusion.

## 5. A continuum collision within the stated tolerances

Consider any set of up to 8% of the positive interface with zero bond conductance. Take all other properties nominal, all contacts real with $z=10^{-5}$ Ω m² on quarter faces. Let $T_0$ and $D_0$ denote the unloaded cross transfer and the full sense driving-point resistance. The following bounds cover both intact and damaged samples.

* The nominal lower trial ignores the absence of bond material. That can only decrease trial energy. Thus $T_0\ge52.13252$ Ω.
* Route the 1D upper current through only the bonded columns. If $d\le0.08$ is the removed fraction, use density $w=1/(1-d)$ on the remaining area, zero elsewhere, in units of the full-face mean. The flux has no lateral components in the core, so discontinuities along the column sides introduce no normal mismatch. The entire core and bond cost increases by $1/(1-d)$. The foil flows now interpolate directly between the outer pad density and $w$. For $p$ both face densities have mean square at most two. Their difference has root mean square at most $1+\sqrt{d/(1-d)}<2$. Consequently $2V+4S$ bounds the foil cost, giving $T_0\le56.68476$ Ω. For a full dipole the corresponding bounds are $4V+9S$ plus $8z/A$ in direct contact cost. Both driving-point resistances are below 57.487 Ω.

Now multiply all positive material coefficients, including bond and kinetic conductances, by $t\in[0.95,1.05]$ and divide external contact impedances by $t$. The full matrix scales by $1/t$. With a resistive $Y=10^{-9}$ S shunt on the sense pair the measured scalar is exactly

$$
y(t)=T_0/(t+YD_0).
$$

The checked endpoint inequalities guarantee $y(1.05)<54.5<y(0.95)$ Ω. Every sample in this subclass has an admissible realization with the same reading of 54.5 Ω. All pass the simulated compliance test below. This is one scalar transfer with force voltage used only as a range flag. Additional independent observables could break this construction. Any deterministic rule declaring this scalar intact would fail on two fully blocking 2 × 2 mm patches. No noise or mesh approximation is involved.

### Whole-cell ambiguity

For a stack of $L$ two-terminal leaves sharing the same pair of ideal bus potentials, the accessible admittance at frequency $\omega$ is $\sum_j Y_j(\omega)$, even for distributed, nonuniform individual leaves. Exchanging two leaves preserves the whole response function for every simultaneous or adaptive drive. A one-leaf defect can therefore lie at any depth. More generally an arbitrary number of surface probes that see an identical, permutation-invariant bus coupling cannot identify the ordering. For a two-wire voltage readout, the arbitrary series contact law adds a stronger obstruction. For two passive interior scalar impedances $Z_1,Z_2$, assigning total series impedances $Z_2+R$ in one world and $Z_1+R$ in the other gives the identical sum by construction for any $R>0$. If there are bounds on those contacts or informative spatially distinct buses, the argument must be rechecked.

In the scalar passive shunt model a bridge of conductance $G$ across an element of resistance $R$ changes the reading to $R/(1+GR)$. Two closed relative-error intervals overlap exactly for $GR\le 2\epsilon/(1-\epsilon)$. For instance if $R=1$ mΩ a 60 dB budget permits overlap through $G\approx2.002$ S. This is a terminal-equivalence calculation, with no thermal limits or claims about physical fault safety.

## 6. Finite readout and independent volume test

Let $T_c$ denote the full complex unloaded transfer, $D_c$ the complex sense driving impedance and $Y$ the differential input admittance. The loaded transfer is $T_L=T_c/(1+YD_c)$. For $|Y|\le2$ nS, $|D_c|\le10$ kΩ and $|T_L|\le1500$ Ω the in-phase error from loading is at most 0.030 Ω. The impedance bound must be warranted for the actual reading. A previous acquisition with arbitrary drift cannot establish it. Force compliance and loading limits place a real restriction on coverage.

The numerical replay normalizes to a 1 μA small-signal amplitude with a 2 mV incremental compliance gate. Assume removal of DC bias, valid operating point, delivered current, stable phasors and a 20-bit differential converter spanning ±2.048 mV. ADC and final nearest-milliohm rounding cost at most 0.002454 Ω combined. The replay adds 0.015 Ω residual in the adverse direction plus the specified relative error, within the 0.05 Ω budget. These are measurement requirements in a simulation. They are neither a hardware qualification nor a protocol for live cells.

* **certificate.py** assembles no spatial truth matrices. It checks the 1D trial fields, spatial cutoff estimates and loaded overlap inequalities via rational calculations. **certificate.json** records display values. Fields named threshold_40, threshold_50 and threshold_60 refer specifically to remaining bonded fraction 1/16. The critical radii describe contact of the scalar outer bounds, not a physical optimality result.
* **volume.py** is an independent three-dimensional cell-centered finite-volume forward solver. It has no imports from the trial or decoder code. Each porous voxel has two conservation unknowns. Normal resistances combine adjacent half-cell thicknesses and any internal bond. The top bond and the four outer footprints couple otherwise laterally uniform stacks. A cosine basis diagonalizes the insulating lateral grid on each side of that bond. Internal vertices in each mode are removed by positive conductance Schur updates. The constant mode uses a grounded gauge. A spatial Krylov solve on nonuniform face fluxes enforces equipotential contacts including their impedance drop and continuity on the bonded pixels. The current through the bond is constrained to the prescribed mean. Reciprocity, energy and interface residuals are checked. The complex external impedances span $10^{-5}$ to $10^{-2}$ Ω m² by pad on the main cases. The final two cases use the real contact law of the exact collision. Each record is independent.
* **volume.csv** gives unloaded responses and loaded responses with $Y=(1+i)$ nS in the main cases. It uses 1 nS real in the collision pair. The full grid has $n^2$ lateral cells and $5m$ scalar unknowns through thickness, counting both porous phases. The four resolutions range from 128,000 to 8,192,000 scalar volumes. The finest solutions give 64.864 Ω for the stripe, 67.293 Ω for the square and 54.592 Ω for one intact draw. The finest two-patch and intact collision scales are 1.02117 and 0.95682. Grid sensitivity is visible, especially for patchy blocking, and the numerical residual is not a continuum mesh bound.
* **crosscheck.py** assembles two 12 × 12 × 40 reference systems directly in 3D, keeping all terminals in one sparse solve. Differences within each metallic collector use a scaled coordinate basis. Iterative refinement evaluates residuals on individual edge differences. A discrepancy in the sign of the original modal mutual response was detected and corrected before the final run. The rechecked coarse modal and direct complex transfers, force impedances and sense impedance magnitudes agreed to within 2.3 × 10⁻¹⁵ relative. This comparison checks agreement for two discrete problems.
* **replay.py** uses the integer input and flags to check compatibility. **replay.csv** contains 49 solutions × 5 levels × 2 error signs. Of 490 records, 120 intact records were compatible, 250 selected severe-defect records were outside the intact envelope, and 120 additional small or twin-defect records were compatible. An implementation equating compatibility with health would silently miss defects. The exact matching pair at 54.5 Ω is a further algebraic check recorded in the last columns before timing in volume.csv. The noisy replays use unscaled records.

The model omits dynamic concentration gradients, state changes, nonlinear kinetics, thermal feedback, frequency-dependent porous diffusion, mixed capacitive shunting, electrochemical short growth and arbitrary external circuits. The battery-specific PDE inequalities and numerical verification are external to Lean. None of these examples validates detection of thermal runaway, lithium plating or arbitrary defects in commercial batteries.

## Recheck

Run in a working copy with Python 3.12, NumPy, SciPy and SymPy and assertions enabled. The volume test overwrites its timing column. The first and last checks can use the included volume data without rerunning the forward solver.

~~~sh
python -B certificate.py
python -B crosscheck.py
python -B volume.py
python -B replay.py
~~~

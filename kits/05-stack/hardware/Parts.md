# Two-sided 350 kHz reflection measurement

**Build proposal for an electrically inert, sealed acoustic surrogate.** The acceptance inequalities below are engineering requirements. No fixture, specimen, probe pair or instrument has passed them here. The numerical experiment supplies idealized acoustic incident fields at the specimen planes. An electrical network analyzer would measure a different quantity. This note defines a sufficient conversion and identifies what must be measured before applying the decoder to hardware. No healthy specimen is needed.

## Fixture and measurement chain

| Item | Proposed implementation | Qualification still required |
|---|---|---|
| Probes | Two unfocused [Ultran GS350-D19 immersion units](https://ultrangroup.com/products/transducers/vlf/immersion/), nominal 350 kHz, 19 mm active diameter, opposed on axis. GS200-D19 and GS500-D19 are separate options at 200 and 500 kHz. | Obtain serial-specific complex through response, impedance, permissible continuous excitation and immersion rating. The catalog center frequency supplies no lower tracking bound. |
| Readout | [Keysight E5061B-3L5 LF–RF network analyzer](https://www.keysight.com/us/en/assets/7018-02240/technical-overviews/5990-4390.pdf), 50 Ω S-parameter ports, 5 Hz to 3 GHz. Use a full two-port electrical calibration at the ends of the test cables with a suitable type N 50 Ω kit such as 85032F. Leave probe adapters attached during acoustic calibration. | Check standards and kit definitions at 350 kHz. Retain raw complex waves, drift checks, IF bandwidth and temperature. A low receiver floor cannot bound fixture feedthrough or the entire measurement error. |
| Guide | Proposed two 20 mm long water columns, each with a 10.000 mm square bore through a 50 mm square stainless block. Removable center cassette, coaxial fiducials, replaceable rear and front face seals outside the exposed square. Center the piezos at the far ends to within 0.1 mm. The nominal radial margin over the bore corners is 2.429 mm. | Measure wall mobility, parallelism, leaks, entrained gas, bypass transmission and registration. Thick steel is only a candidate for approximating the mathematical rigid wall. |
| Registration | Opposed flat stops and independent measurement of both specimen face planes. [PI V-551 stage family](https://www.pi-usa.us/en/products/precision-motorized-linear-stages/heavy-duty-stages-for-industrial-automation/v-551-precision-linear-stage-1200204) for positioning a calibration reflector. | Encoder repeatability alone misses pitch, reseating, wedge, expansion and pressure-dependent thickness. Control the **acoustic** delay. |
| Field witness | [Precision Acoustics NH0200, 0.2 mm needle hydrophone](https://www.acoustics.co.uk/product/0-2mm-needle-hydrophone/) with compatible preamplifier, power supply and phase-coherent receiver. Use the [calibration sheet](https://www.acoustics.co.uk/wp-content/uploads/2022/03/NH0200-0.2mm-Needle-hydrophone-TDS-V1-0222.pdf) and order a complex calibration covering 350 kHz. | Use a common sensor for relative maps. Its *absolute* calibration uncertainty below 1 MHz is much larger than the required tracking drift. Bound aperture averaging, angular response, phase, access slots, scattering and transfer from a removable mapping fixture. |

Use the four-leaf sequence and dimensions in [Materials.md](../physics/Materials.md), nominal 878.2 µm total for the laminate. An inert proxy must be characterized independently. Keep liquid out of its internal interfaces. Any extra window, coating, edge seal, clamp and support path needs to enter the physical calculation or a bounded residual. Pressure and normal velocity are referred to the two **outer specimen surfaces**, with real reference impedance $Z_0=1.50$ MRayl. Measure water temperature, density, loss and phase speed with a known-length witness path in the same bath. Correct departures from $Z_0$ and the nominal 1,500 m/s using the measured water two-port or carry the residual explicitly.

At **350,000 Hz** excite port 1 with port 2 terminated, then reverse, retaining $S_{11},S_{21},S_{12},S_{22}$. Require linearity and stationarity over both directions. Suggested commissioning settings are 10 Hz IF bandwidth, at least 0.5 s settling per direction and eight repeated pairs. Verify settling by doubling it. Acquire references before and after. Reject drift beyond the allowance below. A continuous sinusoid needs no wideband pulse or arrival picker. Check source frequency, spectral purity, leakage and the actual passband by a narrow sweep about the operating point. Frequency offsets and transients need a bound on their effect, including any high-Q fixture modes. The acquisition is on a seconds scale, separate from computational decoding time.

### Power and signal levels

The [Keysight specifications](https://www.keysight.com/us/en/assets/7018-02242/data-sheets/5990-4392.pdf#page=3) and [configuration overview](https://www.keysight.com/us/en/assets/7018-07521/technical-overviews-archived/5990-7847.pdf#page=3) cover low-frequency S-parameter operation and source settings. Proposed laboratory limits are no DC bias, no external amplifier, start at −20 dBm, then use at most **1 mW available** at the calibrated port including source error. Stay below the serial-specific manufacturer's limits and verify piezo voltage and current separately. With 50 Ω real reference and a passive load, 1 mW means 223.61 mV RMS incident, at most 447.22 mV RMS total and 8.95 mA RMS at that plane. Matching networks and resonances can produce larger internal amplitudes. One ideal 1 mW uniform traveling wave over 100 mm² in water would be 3.87 kPa RMS. Standing-wave pressure requires a separate measurement. Proposed commissioning stops are any leak, bubble, nonlinearity, saturation, rise exceeding 1 °C or local pressure above 5 kPa RMS including uncertainty. These are project limits for a passive surrogate, with no safety or performance claim for a cell or person.

## Why measure all four electrical responses?

A single scalar simulation launches a wave at one face and sets the other face's incoming characteristic to zero. An idle receiving piezo can return sound even under a perfect electrical termination. Measuring both directions permits correction of that return. With time convention $e^{i\omega t}$ let the local incident and reflected pressures be $(p\pm Z_0 v_n)/2$ respectively, with velocity positive **into** the specimen at either end. The norm is spatial RMS, summed in squares over ports. In a passive planar rigid-wall stack the acoustic scattering map splits as $R\oplus R_\perp$ on the two constant modes and the remaining transverse modes. Both blocks are contractions. The desired complex readings are $R_{11},R_{22}$. Other normalization conventions, including interpreting the pressure at an oblique mode as a one-way characteristic, need conversion.

### An explicit relaunch bound

With each electrical channel scaled by its own mean transduction, write the actual incident fields for both excitations as the columns of $(A_0,A_p)$ in constant and transverse coordinates. A linear fixture gives

$$
 A_0=I+B R A_0+C R_\perp A_p,\quad
 A_p=U+G R A_0+F R_\perp A_p,\quad
 X=R A_0+V^* R_\perp A_p .
$$

Here $U,V$ are bare launch and receive deviations. $B$ returns constant modes, $C,G$ transfer between subspaces, $F$ returns transverse modes and $X$ is the normalized electrical return after subtracting direct feedthrough. All matrix and operator norms below are induced Euclidean norms unless marked otherwise. Require a well-posed loaded fixture. Set

$$
 Y=X(I+B X)^{-1},\qquad J=C-BV^*.
$$

The equations give $I+B X=A_0-J R_\perp A_p$ and the exact factorization

$$
 Y-R=(V^*+R J)R_\perp A_p(I+B X)^{-1}.
$$

Thus the **post-correction** effective receive and incident operator norms $\|V^*+R J\|,\|A_p(I+B X)^{-1}\|\le0.15$ suffice for $\|Y-R\|\le0.0225$. A bare free-field beam map alone cannot establish this. Also check the **physically loaded** shapes normalized by their plane parts, $\|A_p A_0^{-1}\|\le0.15$, and their receive duals. Individual column tolerances do not imply an identical operator-norm tolerance. Compute the largest singular value of the combined map with uncertainty.

A stronger sufficient example, conditional on measured operator bounds, is

$$
 \max(\|U\|,\|V\|)\le h=.07,\quad \|B\|\le b=.30,\quad
 \max(\|C\|,\|G\|)\le c=.01,\quad \|F\|\le\beta=.20.
$$

Set $P=1/(1-b)$. Substitution gives

$$
 \|A_p\|\le a=\frac{h+cP}{1-\beta-c^2P}<.10538,\quad
 \|A_p A_0^{-1}\|\le d=\frac{a(1+b)}{1-ca}<.13714.
$$

Indeed $\|A_0\|\le P(1+c\|A_p\|)$ and its least singular value is at least $(1-ca)/(1+b)$. The receive dual obeys the same argument for the adjoint system. The two factors in the error formula are bounded by $h+c+bh=.101$ and $d/[1-(c+bh)d]<.13773$. This also gives $\|X\|\le P(1+ca)+ha<1.44$. The illustrative return bound $\beta$ may be unattainable across all evanescent modes. Directly bounding the measured factors and their unresolved tails avoids requiring this particular $\beta$. If only finite propagating modes are tested, an independent omitted-mode bound is mandatory.

## From raw coefficients to a complex uncertainty disk

Write the electrically calibrated scattering matrix as

$$
 M=D+T\odot X+E+N,
$$

where $D$ is direct reflection and leakage, $T$ is complex tracking for each channel pair, $\odot$ is entrywise multiplication, $E$ contains systematic residuals and $N$ is additive noise. Estimate

$$
 \widehat X=(M-\widehat D)\oslash\widehat T,\qquad
 \widehat Y=\widehat X(I+\widehat B\widehat X)^{-1}.
$$

A **sufficient** set of acceptance gates for each frequency follows. Hats include all calibration work and its uncertainty. Write $r=10^{-S/20}$ at declared full-scale SNR $S$ dB.

| Quantity | Limit |
|---|---:|
| $\min_{ij}\vert \widehat T_{ij}\vert$ | ≥ 0.05 |
| $\max_{ij}\vert T_{ij}/\widehat T_{ij}-1\vert$ | ≤ 0.00125 |
| $\max_{ij}\vert (D-\widehat D+E)_{ij}\vert$ | ≤ 0.00010 |
| $\max_{ij}\vert N_{ij}\vert$ | ≤ $0.0125r$ |
| $\Vert B\Vert ,\ \Vert B-\widehat B\Vert$ | ≤ 0.30, 0.0008 respectively |
| $\Vert X\Vert ,\ \Vert \widehat X\Vert$ | both ≤ 1.50 |
| $\Vert (I+\widehat B\widehat X)^{-1}\Vert$ | ≤ 1.40 |

Include electrical loading, finite converter resolution, receiver nonlinearity, residual drift, frequency errors, wall compliance, solid shear and any other unmodeled physical error in the appropriate terms. Do not allocate the full budget to each. The gate on true $X$ follows from the sufficient example or an interval enclosure. The true tracking, direct terms, effective profiles and other latent quantities require independent metrology.

The Frobenius bound gives $\|\widehat X-X\|\le .00125\sqrt2(1.50)+2(.00010+.0125r)/.05$. Exactly,

$$
 (\widehat Y-Y)(I+\widehat B\widehat X)
 =(I-YB)(\widehat X-X)+Y(B-\widehat B)\widehat X .
$$

Use $\|Y\|\le1.0225$. Hence

$$
 \|\widehat Y-Y\|\le
 1.40\left[(1+.30\cdot1.0225)(.006652+.50r)
 +1.0225\cdot.0008\cdot1.50\right]
 <.01390+.915r .
$$

Use outward-enclosed arithmetic, allowing ≤0.001 extra complex error per reported diagonal for computation and ≤0.000708 for rounding real and imaginary parts separately to the nearest 0.001. Thus for each reported coefficient $y_j$ a sufficient end-to-end disk is

$$
 \boxed{|y_j-R_{jj}|\le .0225+.016+10^{-S/20}.}
$$

This excludes variations of the specimen already covered by its physical uncertainty set. The disk uses unit incident **acoustic** pressure amplitude as full scale. An SNR specified relative to an electrical carrier or a small received echo must be converted.

| S (dB) | Max raw complex additive error per S parameter | Equivalent 50 Ω wave voltage at 1 mW RMS reference | Final disk |
|---:|---:|---:|---:|
| 40 | $1.25\times10^{-4}$ | 27.95 µV | 0.048500 |
| 50 | $3.953\times10^{-5}$ approximately | 8.84 µV | 0.041663 rounded up |
| 60 | $1.25\times10^{-5}$ | 2.80 µV | 0.039500 |

[Keysight, Table 1](https://www.keysight.com/us/en/assets/7018-02242/data-sheets/5990-4392.pdf#page=3) lists 115 dB dynamic range at 100 kHz–1 MHz and 10 Hz IF bandwidth, falling to 90 dB at 3 kHz IF bandwidth for this option. At +10 dBm maximum, the former corresponds to a matched receiver RMS floor around −105 dBm, roughly $5.62\times10^{-6}$ of a 0 dBm excitation. That is only 6.94 dB below the **peak complex** allowance at 60 dB. Directivity, drift and distortion are separate. RMS specifications and repeated scans do not prove a deterministic bound. If noise has only a statistical model, state the exceedance probability separately or abstain.

## How to attempt qualification

1. **Separate electrical and acoustic planes.** After electrical calibration, use three independently characterized acoustic reflectors at each isolated end. Candidate standards are a water extension with characterized termination and an optically flat plate at two delays separated by a quarter wavelength, nominally 1.07143 mm in water at 350 kHz. Include actual complex plate response, diffraction and multiple reflection. Avoid assigning a zero reflection to an unmeasured absorber. A [comparison of commercial tank linings](https://www.acoustics.co.uk/wp-content/uploads/2023/10/Comparison-of-HF-Absorbers-TDS-V1-0322.pdf) targets ≥1 MHz. A fourth load and additional known through lengths test the reconstruction. See also [experimental pulse-echo and pressure mapping](https://pmc.ncbi.nlm.nih.gov/articles/PMC4560723/).
2. **Identify error coefficients.** For independently mounted end fixtures take $B$ diagonal. Each isolated return has $m=d+tq/(1-bq)$ for known acoustic $q$. Solve the three rows $[1,q,mq](d,t-db,b)^T=m$. Enclose the solution for uncertain $m,q$ and recover $t$. For a nominal linear system $H x=g$, approximate solution $x_*$ and perturbation bounds $\Delta_H,\Delta_g$, a sufficient error bound is $\|H^{-1}\|(\|g-Hx_*\|+\Delta_g+\Delta_H\|x_*\|)/(1-\|H^{-1}\|\Delta_H)$ when the denominator is positive. Subtract off-diagonal electrical leakage using isolated acoustic paths. Recover each remaining through tracking coefficient from the known full water two-port $Q$ via $X_{\rm std}=Q(I-BQ)^{-1}$. Reject near-zero divisors. Include fixture multimode errors for the standards themselves. The plate standards alone cannot identify acoustic cross-coupling between heads. Independently bound that effect or expand the calibration. With pure round-trip phase drift, 0.00125 tracking error at 350 kHz spends the entire allowance at roughly **0.43 µm** one-way path error. Common-path delay witnesses and temperature control are important.
3. **Resolve pressure and velocity.** In an instrumented replica spool raster both loaded fields with independent source and reverse excitations. Use at least two axial planes, 16×16 then 32×32 midpoint samples and an additional plane for consistency. In ideal water with axial coordinate increasing into the specimen, the plane means at $z=0,\lambda/4$ yield $A=(P_0+iP_1)/2$, $B_{\rm wave}=(P_0-iP_1)/2$. With complex mean errors ≤$\eta$ on each plane and a passive one-sided load, the reflection ratio error is ≤$2\eta/|\widehat A|$. Translate to the face. For transverse cosine mode $(m,n)$ use $q_z^2=k^2-(m^2+n^2)\pi^2/W^2$ and basis $\cos(q_z z),\sin(q_z z)/q_z$ including its zero limit. Recover $v_z=-\partial_z p/(i\omega\rho)$. Reject poorly conditioned inversions and unbounded evanescent extrapolation. Check receiver reciprocity with the correct electrical terminations. A scalar example of field verification is observed RMS deviation 0.12 times the observed mean with full field RMS error ≤0.025 times that mean. The true normalized deviation is then ≤$(.12+.025)/(1-.025)<.149$. Repeat as an operator estimate for both inputs. To bound the relaunch matrix, illuminate the probe fixture in reverse with a spanning set of calibrated transverse fields and recover its return on that basis. Two piezos alone do not perform that characterization.
4. **Bound unsampled content.** In an ideal source-free rigid square water interval with planes at least $s$ from each end and nonconstant RMS pressure ≤$M_*$ at each end, midpoint quadrature of the plane mean aliases only cosine indices $(2Nj,2Nl)$ with integers $j,l\ge0$ and $j+l>0$. For $2\pi N/W>k$, the evanescent interpolation coefficient from either end is bounded by $e^{-\alpha s}$, by the hyperbolic-sine interpolation formula. Here $\alpha\ge a_*(j+l)$ with $a_*=\sqrt{(2\pi N/W)^2-k^2}/\sqrt2$. Cauchy–Schwarz on the RMS-normalized cosine basis and the geometric series give a mean alias bound $4M_* e^{-a_*s}/(1-e^{-2a_*s})$. At $W=10$ mm, $N=16$, $s=2$ mm and $f\le500$ kHz with $c=1500$ m/s this is below $3.66\times10^{-6} M_*$. This is a **plane-mean** bound only. It does not cover missing edge samples, hydrophone perturbation, velocity reconstruction, transverse RMS or wall motion. These are unresolved qualification steps.
5. **Challenge and reject.** Vary terminations, reseat the cassette, perturb the source level, reverse the specimen and use independently characterized challenge loads. Report all failed or missing gates as **INDETERMINATE**. Finite challenge tests can falsify a proposed uniform discrepancy bound. They cannot establish it over untested specimens.

A lower-frequency control illustrates the tradeoff. The first nonconstant cutoff of the ideal water guide is $c/(2W)=75$ kHz. At 60 kHz a one-way evanescent component decays over 50 mm by $e^{-0.05\sqrt{(\pi/W)^2-k^2}}<8.08\times10^{-5}$. At 350 kHz several transverse modes propagate. Suppression in a low-frequency guide alone establishes no depth discrimination.

**Unmet gates.** Neither the hypothetical relaunch bounds nor the raw-error limits are manufacturer specifications. Guide motion, inaccessible field samples, transfer from field mapping to a sealed fixture, effective tracking and real solid-layer mechanics could each invalidate this design. No real specimen verdict follows from this note.

# Acoustic properties for an electrically parallel laminate

This is a composite numerical specimen. The geometry comes from one battery study, the acoustic properties from a different cell, and the insulating interleaf is a design choice. None of these references certifies a tolerance interval for the assembled specimen. All calculations below use one-dimensional, normal-incidence, longitudinal propagation. A mechanical pressure release and a change of electrical resistance are distinct physical hypotheses.

## 1. Dimensions and through-thickness properties

The proposed stack repeats a **single-sided** Cu / negative coating / separator / positive coating / Al leaf. Insert one insulating polymer film between consecutive leaves. The 200.8 µm leaf plus a nominal 25 µm film makes a repeat of 225.8 µm. For $N$ leaves with no outside films the thickness is $225.8N-25$ µm. The four-leaf example is 878.2 µm. External coupling layers, fixtures, adhesive and packaging require separate treatment.

The following table combines the **measured dimensions** in [Chen et al., Table II](https://pure-oai.bham.ac.uk/ws/files/96660426/Chen_2020_J._Electrochem._Soc._167_080534.pdf#page=7) with reference speeds and densities from [Feiler et al., Table 1](https://chemistry-europe.onlinelibrary.wiley.com/doi/pdf/10.1002/batt.202400478#page=3), using the discharged endpoint for the coatings. The final two columns are calculations, $Z=\rho c$ and $t=d/c$. With SI inputs, divide $Z$ by $10^6$ for MRayl. The numerical values of $\rho c$ in the source table correspond to MRayl even though its heading reads GRayl. A factor of 1,000 matters when combining sources.

| Layer | Thickness (µm) | Density (kg/m³) | Longitudinal speed (m/s) | Z (MRayl) | Direct one-way time (ns) |
|---|---:|---:|---:|---:|---:|
| Copper | 11.7 | 8,940 | 4,660 | 41.6604 | 2.511 |
| Graphite coating | 85.2 | 1,579 | 1,625 | 2.5659 | 52.431 |
| Separator | 12.0 | 696 | 1,605 | 1.1171 | 7.477 |
| NCM coating | 75.6 | 2,928 | 1,447 | 4.2368 | 52.246 |
| Aluminum | 16.3 | 2,700 | 6,250 | 16.8750 | 2.608 |
| Insulating film, assumed | 25.0 | 1,400 | 2,300 | 3.2200 | 10.870 |

**Geometry provenance.** [Chen et al., J. Electrochem. Soc. 167, 080534 (2020)](https://doi.org/10.1149/1945-7111/ab9050) measured the LG M50. Its negative coating contains graphite and silicon oxide. Its wound construction differs from this proposed parallel stack. The final simulation table in Chen rounds the collector dimensions. We keep the measured dimensions.

**Acoustic provenance.** [Feiler, Gold, Hartmann and Giffin, Batteries & Supercaps 8, e202400478 (2025)](https://doi.org/10.1002/batt.202400478) used a 12 Ah pouch cell. Their electrode mock stacks had double-sided coatings. Porous mock stacks used LP57 and were braced at 25 kPa. Densities and velocities were determined in separate experiments. The velocities are effective component values inferred from mock stacks, and the foil values were sourced by the authors. The real cell used a Z-folded stack, with thinner coating-to-coating spacings and no extra polymer film between its alternating active units. In its interior, successive Cu collectors bound a sequence of graphite, separator, NCM, Al, NCM, separator and graphite. For a wave model the exact order, sharing of foils and exposed first and last surfaces matter.

At the charged endpoint Feiler gives $(\rho,c)=(1498,1859)$ for graphite and $(2879,1310)$ for NCM, giving 2.7848 and 3.7715 MRayl respectively. Their measured coating thicknesses also change. Holding our geometry fixed while swapping endpoint values tests acoustic sensitivity alone. A ±5% speed interval about the discharged state would miss both charged endpoints. The whole-cell speeds of 1,475 and 1,553 m/s in that study should not be assigned to each coating. An alternative comparator, [Yi et al., Table 2](https://doi.org/10.3389/fenrg.2021.806929), lists wetted graphite and NCM111 speeds of 2,610 and 2,470 m/s. The chemistry, input densities and porosity assumptions differ. Agreement across these sources cannot be presumed.

**Insulation.** The 25 µm, 1,400 kg/m³, 2,300 m/s row is a polyimide-like design input. [Dhar et al., Fig. 18](https://web.mit.edu/nelsongroup/outreach/docs/moduli_determination.pdf) use the latter density and out-of-plane longitudinal speed in an illustrative anisotropic layer. Their Tables I and II also show substantial film-to-film and directional differences. [DuPont’s film specification](https://www.dupont.com/content/dam/electronics/amer/us/en/electronics/public/documents/en/EI-10167-Kapton-General-Specifications.pdf) gives 25.4 µm nominal for 100HN, with listed limits of 22.8 and 26.7 µm. No measured 100HN velocity at the proposed frequency is inferred here. Bond lines and incomplete wetting need their own uncertainty budget.

The direct path to a corresponding interface one leaf deeper adds a round-trip delay of approximately 256.28 ns. This is 18.45°, 92.26° and 184.52° at 0.2, 1 and 2 MHz respectively. These phases neglect internal reflections, the finite aperture and dispersion. The observed reflection phase can differ greatly. Ordering can change the complex acoustic response even while an electrical bus only senses the sum of the leaf admittances. Phase sensitivity alone does not prove unique depth localization.

## 2. Absorption over the proposed band

[Feiler et al., Batteries & Supercaps 7, e202400212 (2024), Fig. 2](https://chemistry-europe.onlinelibrary.wiley.com/doi/pdf/10.1002/batt.202400212#page=4) separated a smooth background from the resonant contributions to through-cell attenuation. [An enlarged copy of the plotted fit](https://www.researchgate.net/figure/Panela-displays-the-attenuation-coefficients-of-a-12Ah-Kokam-lithium-ion-battery-over_fig2_381415498) is useful for checking the numbers. Write $f$ in MHz. Two approximate numerical examples read from panel (c) are

$$
 \alpha_{\rm low}\approx1.18 f+0.20 f^2,\qquad
 \alpha_{\rm high}\approx1.90 f+0.08 f^2
 \quad\text{in dB/mm}.
$$

Here low and high refer to states of charge near the two endpoints, roughly 3.3% and 100%. These are rounded readings of plotted coefficients. They are neither independent layer measurements nor certified extrema. The following values come from evaluating the approximate curves. Treat the 0.2 MHz value as an extrapolation for design purposes. At the low end the authors discuss possible beam-spreading bias of up to 0.261 dB/mm. At the high end their first resonance affects approximately 1.8–2.6 MHz. The polynomial alone cannot predict that feature.

| f (MHz) | Low (dB/mm) | High (dB/mm) | Low (Np/m) | High (Np/m) |
|---:|---:|---:|---:|---:|
| 0.20 | 0.244 | 0.383 | 28 | 44 |
| 0.35 | 0.438 | 0.675 | 50 | 78 |
| 0.50 | 0.640 | 0.970 | 74 | 112 |
| 0.75 | 0.998 | 1.470 | 115 | 169 |
| 1.00 | 1.380 | 1.980 | 159 | 228 |
| 1.50 | 2.220 | 3.030 | 256 | 349 |
| 1.70 | 2.584 | 3.461 | 297 | 398 |
| 2.00 | 3.160 | 4.120 | 364 | 474 |

For a pressure-amplitude propagation factor $\exp[-(\alpha+i\omega/c)d]$ with $d$ in metres, use $\alpha=1000\ln(10)\alpha_{\rm dB/mm}/20$. For the equivalent parameterization $\exp[-(\eta+i)\omega d/c]$, set $\eta=\alpha c/\omega$. For discharged graphite at 1 MHz this yields about 0.0411, and for discharged NCM about 0.0366. For charged graphite at 2 MHz it gives about 0.0702. A constant dimensionless $\eta=0.03$ is a convenient lower-loss scenario, giving roughly 1.01 dB/mm at 1 MHz in discharged graphite. It cannot stand for a measured broadband law. The plane-wave calculation is a finite-frequency approximation. A passive causal broadband constitutive model would need a consistent dispersion law as well.

Feiler et al. (2025), Eq. 17 and the following paragraph, apply the same absorption function to the porous coatings and separator, neglecting absorption in the metals and pouch. This is one possible allocation of a fitted cell-level quantity. With this choice the direct round-trip absorption alone in one 172.8 µm total porous thickness at 1 MHz is about 0.48 dB near low charge and 0.68 dB near high charge. The extra insulating film has no measured loss in these data. Do not add a measured resonance peak to a model that already calculates the same multiple reflections. The frequency of a band gap depends on the actual stack. The resonance of the cited pouch does not fix the resonance of these repeated leaves.

## 3. A pressure release is a mechanical assumption

An ideal free surface has zero normal pressure. A dry layer of finite thickness transmits some stress, and an electrolyte-filled electrical debond can transmit far more. To quantify the local difference, take an ideal fluid gap of specific impedance $Z_g>0$, thickness $h$ and propagation coefficient $\gamma$. Let $z_L$ be the load looking into the remaining stack from the gap's far face. Set $t=|\tanh(\gamma h)|$. If $|z_L|\ge L>0$ and $Lt>Z_g$, then

$$
 z_{\rm in}=Z_g\frac{z_L+Z_g\tanh(\gamma h)}{Z_g+z_L\tanh(\gamma h)},\qquad
 |z_{\rm in}|\le Z_g\frac{L+Z_gt}{Lt-Z_g}.
$$

This follows from the two triangle inequalities and the decreasing ratio $(x+Z_gt)/(xt-Z_g)$ for $x>Z_g/t$. For a passive load and positive real cathode impedance $Z_c$, the local reflection differs from the pressure-release value $-1$ by at most $2|z_{\rm in}|/Z_c$. Propagation through upstream layers still has to be bounded separately.

For scale, take bulk air at 20 °C with $c_g=343.2$ m/s and $Z_g=413.3$ Rayl from the [University of Michigan acoustic properties table](https://public.websites.umich.edu/~mejn/tsom/chapters/chapter1.pdf#page=13), a lossless 10 µm gap, $L=1$ MRayl and the nominal discharged cathode. The bounds on the local complex reflection error are approximately 0.00539 at 0.2 MHz and 0.00106 at 1 MHz. This is a conditional reference calculation. Neither the load floor nor bulk air behavior in a thin confined gas film is guaranteed. Thin-film losses, contact stiffness and residual bridges can matter. An electrically defective leaf with unchanged acoustic parameters remains indistinguishable by this mechanical measurement.

**Comparison with the 40 µm numerical gas insert.** For $\rho_g=1.2$ kg/m³, $c_g=343$ m/s, $\eta_g=0.002$ and the same illustrative $L=1$ MRayl floor the local bounds round upward to 0.001321 at 0.2 MHz and 0.000217 at 1 MHz. This calculation compares two idealized terminations. A finite-layer recursion should use the actual complex load at each insert, especially when another defect lies behind it. If a gap is added to the existing layers, each such insert also adds its full thickness to the stack. A model with fixed exterior thickness would need to specify which layers compress or disappear. The illustrative porous $\eta=0.035\pm0.010$ interval brackets the near-discharged 1 MHz examples above but misses the charged graphite example. A fixed state-of-charge window and measured frequency-dependent property ranges are therefore important.

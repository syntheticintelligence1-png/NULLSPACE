# Measuring the (1,1) channel for the single-interface patch test

**Separate instrument requirement.** The electrical two-port in [Parts.md](Parts.md) does not by itself recover a spatial mode. This branch requires phase-resolved pressure maps on **two planes per end**, or a calibrated apparatus producing the same coefficients. It supplies [readout.py](../engine/readout.py), function `patch`, with one or two pairs of complex outgoing coefficients. The two members of a pair come from **the same excitation**, in left then right order. They are not the two separate reflection measurements used by `full`. No intact coupon reference is used.

## What the decoder needs

Use $W=10$ mm, $f=350$ kHz, $Z_0=1.50$ MRayl, $e^{i\omega t}$ and

$$
 \phi_{11}(x,y)=2\cos(\pi x/W)\cos(\pi y/W),\qquad
 P_{11}=W^{-2}\int p\,\phi_{11}\,dx\,dy .
$$

The real basis has unit spatial RMS. Register both maps to the **same physical corners**. A single coordinate reversal changes the sign. At each specimen face write $a=(p+Z_0v_i)/2$ and $b=(p-Z_0v_i)/2$ with $v_i$ directed into the specimen. Retain $a_{11},b_{11}$ on each side. In what follows, $a,b$ without subscripts denote those two-entry vectors.

The two transfer coefficients in each row of [patch.py](../physics/patch.py) start from $(1,1)$, the outer pressure and **outward** scaled velocity of a unit outgoing wave with zero incoming coefficient. With $a=0$, pressure continuity across the candidate plane gives $A_j b_L=B_j b_R$, including a pressure release with zero pressure on both sides. Other transverse modes may illuminate the patch. The derivation uses separation in each intact substack and need not assume a flat launch. If $a\ne0$ there are extra terms. Feeding the raw outgoing pair to this homogeneous test can be wrong.

An exact remedy uses passivity. For the actual excitation, form a mathematical comparison excitation with just its two incoming $(1,1)$ coefficients set to zero, leaving every other incoming coefficient unchanged. Let $b^0$ be its outgoing pair on that mode. In the linear passive model,

$$
 \|b-b^0\|_2\le\|a\|_2 .
$$

Indeed the full scattering operator contracts the incident power norm and projection onto the two selected coefficients has norm one. This compares fields at the specimen ports, even if hardware relaunch depends on the specimen. For the intact planar model $b^0=0$. For a single pressure-continuous interface $b^0$ obeys the row test. This argument requires a well-posed passive specimen, the scalar model in the intact substacks and a correct assignment of the allowed interface set.

## Recovering local waves from water pressure

Let coordinate $s$ increase **outward** from either face. In nominal homogeneous lossless water, $c=1500$ m/s, $\rho=1000$ kg/m³, $k=2\pi f/c$. For transverse mode $(m,n)$ put

$$
 q=\sqrt{k^2-(m^2+n^2)\pi^2/W^2},\quad g=Z_0 q/(\rho\omega),\quad
 P(s)=F e^{iqs}+G e^{-iqs}.
$$

$F$ travels toward the specimen. With $P_1=P(s_0)$, $P_2=P(s_0+\Delta)$, $\theta=q\Delta$,

$$
 F=e^{-iqs_0}\frac{P_2-e^{-i\theta}P_1}{2i\sin\theta},\qquad
 G=e^{iqs_0}\frac{e^{i\theta}P_1-P_2}{2i\sin\theta},
$$

$$
 a=\tfrac12[(1+g)F+(1-g)G],\quad
 b=\tfrac12[(1-g)F+(1+g)G].
$$

The last line converts from oblique traveling waves to the local real-impedance convention. For $(1,1)$, $q=1397.1358$ rad/m and $g=0.9529760$. Even $F=0$ yields $|a/b|=0.0240781$. An outgoing magnitude of 0.252 would bring about **0.00607** of local incoming amplitude, larger than the fixed error allowance. Setting the inward traveling wave to zero alone fails this budget.

Choose $s_0=3.000$ mm and $\Delta=\pi/(2q_{11})=1.124298$ mm in each 20 mm column. Then $\sin\theta_{11}=1$ and $\sin\theta_{00}=0.996998$. The same planes recover the zero-mode incident pressure $D$ on the driven side by using $(0,0)$ and $g=1$. For real water, measure phase speed, impedance, loss, aperture, axial offsets and timing. Invert the calibrated two-plane transfer matrix and bound its difference from the adopted inverse. Reject uncertain or nearly singular inversions. In nominal water a 0.14 µm shift already changes the $(1,1)$ phase by approximately $0.000196$ rad.

### Nulling incoming contamination

First test a single normal shot. If the norm of the incoming pair exceeds its gate, use two additional independent trim excitations, one per end. A proposed trim actuator has four equal quadrants with alternating signs on adjacent quadrants. In the ideal square the signed pattern has zero mean and projection $8/\pi^2$ on $\phi_{11}$. This is an overlap at the launch plane only. The two catalogued single-element probes in [Parts.md](Parts.md) cannot independently command the four quadrants.

Measure both incoming coefficients for each excitation with one phase reference. Let $\widehat U$ have the two measured trim vectors as columns. Combine **all** measured pressures coherently with weights $(1,c_1,c_2)$, $c=-\widehat U^{-1}\widehat a_{\rm main}$. For example, $\sigma_{\min}(\widehat U)\ge0.10$ and $\|\widehat a_{\rm main}\|_2\le0.02$ in one common amplitude unit imply $1+|c_1|+|c_2|\le1.283$. Reject poorly conditioned trims, saturation or material changes between exposures. Linearity permits a synthetic combination without replay. Count every trim in acquisition time and propagate **the actual weights** through noise and calibration bounds. Measured cancellation does not imply true cancellation. The next test bounds the remainder even when weights were chosen using noisy observations.

## An explicit sufficient gate

Let $r=10^{-S/20}$ for requested full-scale SNR $S\in\{40,45,50,55,60\}$ dB. Hats denote estimates after any coherent combination. Require $|\hat D|>0$, traceable signal levels and the following bounds **relative to this same complex pressure scale**.

1. Each combined pressure coefficient on both planes and each side, for $(0,0)$ and $(1,1)$, has absolute complex error ≤$(0.0004+0.20r)|\hat D|$. At total weight ≤1.5 a sufficient per-shot error is that value divided by 1.5. Include noise, mapping, calibration, residual leakage from other modes, phase drift and reconstruction of obstructed regions. The additive part alone at 60 dB calls for $0.0002|\hat D|$, about 74 dB on the combined map. The output SNR is not a raw sensor rating.
2. The largest measured plane coefficient divided by $|\hat D|$ is ≤1 for $(1,1)$ and ≤2.2 for $(0,0)$. Let $H$ be the true pressure-to-local-wave matrix defined by the two-plane inversion above. Require maximum absolute row sum $\|\hat H\|_\infty\le1.004$ and $\|H-\hat H\|_\infty\le0.0002$ for each side and mode. Use measured parameter intervals or a certified calibration. Nonseparable water propagation needs a separate residual allowance. The nominal row sums are ≤1 for $(1,1)$ and ≤1.003012 for $(0,0)$.
3. Require $\|\hat a\|_2\le0.001|\hat D|$ and $\max_j|\hat b_j|\le|\hat D|$. Retain both complex values. Include the calibration of relative phase between the two heads and the sign from orientation.
4. Bound all remaining physical discrepancies by 0.001 per normalized **outgoing coefficient**, measured against an admissible ideal pair for the true class, with the same specimen across both shots. This includes any unaccounted wall motion, mechanical model error or geometric mismatch. Numerical evaluation and final digital rounding must together cost ≤0.00001 per coefficient. These are separate qualification duties.

The first two checks bound each recovered local coefficient's error relative to $|\hat D|$ by

$$
 (1.004+.0002)(.0004+.20r)+.0002 M,
$$

with $M=1$ or $2.2$ respectively. Hence each $(1,1)$ coefficient has error ≤$e=.0007+.25r$, and $|D-\hat D|/|\hat D|\le d=.001+.25r$. For each side the common **complex** normalization and the passive comparison give

$$
 \left|\frac{\hat b_j}{\hat D}-\frac{b^0_j}{D}\right|
 \le\frac{e+.001+\sqrt2 e+d}{1-d}
 \le .003703+.85656r .
$$

Here $|D|\ge(1-d)|\hat D|$, the $\sqrt2 e$ accounts for both incoming coefficients, and the last inequality uses $r\le.01$. Including step 4 gives a total below **$0.005+r$ per complex coordinate**. This is a sufficient deterministic budget. Statistical RMS noise alone does not certify it. If only a noisy operating-point estimate is available, abstain.

Submit the real and imaginary parts of each $\hat b_j/\hat D$ rounded to the nearest millionth in the integer pair format of `patch`. Nearest rounding costs at most $\sqrt2/(2\times10^6)$. The decoder widens the noise term to whole millionths. A second independent normal excitation may be evaluated identically, with its own $D$. Do not normalize the two ports by different values. A small or zero signal can still leave several interfaces compatible. Failure to see this mode cannot establish intactness.

## Spatial sampling and remaining qualifications

Use registered midpoint grids, initially 16×16 and 32×32. On an ideal rigid square in homogeneous water, the midpoint cosine projection onto $(1,1)$ aliases only indices congruent to $\pm1$ modulo $2N$ on **each** axis. Excluding the desired index, these high modes are evanescent. If each end of a source-free interval has nonconstant pressure RMS ≤$M_*$ and the sample plane is at least $s$ from either end, set

$$
 a_* = \sqrt{((2N-1)\pi/W)^2-k^2}/\sqrt2.
$$

An alias with indices $2Nj\pm1$, $2Nl\pm1$ has longitudinal decay ≥$a_*(j+l)$ for nonnegative $j,l$ with $j+l>0$. A zero value of $j$ or $l$ contributes just the positive harmonic 1. Each positive index contributes at most two choices. Hyperbolic-sine interpolation bounds the contribution from either end by the decay factor $e^{-a_*s(j+l)}$. Orthogonality, Cauchy–Schwarz and the resulting geometric sum give absolute projection alias error ≤$4M_* e^{-a_*s}/(1-e^{-2a_*s})$. At $N=16$, $s=3$ mm this is below $5.40\times10^{-9}M_*$ in nominal water. This controls ideal point sampling only. A hydrophone raster still needs access, a phase reference, bounds on spatial averaging, probe scattering, mechanical repeatability and transfer to the loaded fixture. The very small alias bound does not bound those errors.

The [independent numerical test](../transport/modes.py) prescribes zero incoming $(1,1)$ at the specimen, reads the acoustic fields directly and exercises no pressure raster, trims or optical position metrology. Its spatial refinement is a computational check. No measured array transfer matrix, loaded two-plane experiment or proof of the 0.001 apparatus discrepancy is supplied. Set `qualified` only after these conditions are established and `closed` only with independent evidence for the physical family. Otherwise withhold a positive classification.

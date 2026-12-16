# A four-layer via test coupon

## What is proved

For the circuit and deterministic uncertainty set below, **every** admissible scan at 50 dB aggregate passive-voltage SNR identifies the correct one of 97 hypotheses. These are an intact stack and two conductance bands at each of 48 three-dimensional via locations. The discrete decision uses 4,656 integer projections. The proof covers continua of via strengths, common scale, independent per-bond errors, extra bounded model discrepancy and additive noise.

There is also an exact first-overlap threshold for a specified convex enclosure of the responses. An explicit indistinguishable pair of physical circuits bounds what even a better method could achieve with the same 336 scalar channels. Neither threshold is a universal property of chips. This is a designed, normalized resistor-network test coupon. No claim concerns production hardware, human tissue or the economics of a test system.

| Quantity | Result |
| --- | ---: |
| Largest relative RMS error in parts per billion that separates all pairs by their assigned integer cuts | 3,504,030 |
| Corresponding sufficient SNR, rounded upwards | 49.109 dB |
| Exact continuous outer-set first contact, expressed approximately | 49.1084515 dB |
| Two different admissible via depths with the same noisy data | 44.82589 dB |
| Intact and conductance-loss circuits with the same noisy data | 42.69427 dB |
| Alternative peak-error certificate against 0.040 full scale | 57.359 dBFS sufficient |

The exact physical critical SNR for guaranteed unique localization with these channels lies between the constructive collision and sufficient bounds. A real-valued outer set can intersect even though no physical pair intersects there. The algorithm rounds noise radii upwards and uses integer ADC readings.

## Hardware and state contract

The graph is a 4 by 4 by 4 lattice of 64 nodes labelled by zero-based coordinates, with index $x+4y+16z$. All 96 horizontal nearest-neighbor bonds have nominal conductance 1, 4, 8 or 64 on successive levels, starting with the top. The 48 vertical bonds have conductance 20, 18 or 16 according to their starting level $z=0,1,2$. A site $(x,y,z)$ connects to $(x,y,z+1)$. This is a design prior, with no scan of an intact specimen required.

* Hypothesis 0 is intact. IDs $1+j$ and $49+j$ refer to the via starting at lattice index $j$ for $0\le j<48$.
* A single via may have a multiplier $u\in[0.05,0.20]$ for loss or $u\in[5,15]$ for shunt. All other multipliers equal one. These are electrical states. Multiple faults, milder faults, shorts to arbitrary nets and other process mechanisms are excluded.
* Each resulting conductance $g'_e$ becomes $g'_e(1+\delta_e)/\tau$, with common resistance scale $0.75\le\tau\le1.25$ and arbitrary real $|\delta_e|\le\eta=0.001$. These parameters and the fault remain fixed within a scan. Broad common variation and narrow independent tolerances are deliberate design choices.
* A separate allowance covers any extra error in each transfer resistance of magnitude at most $\rho(R^{\rm actual}_{ii}+R^{\rm actual}_{qq})/2$ for $\rho=10^{-4}$. The energies refer to the actual uncertain graph **before** the extra discrepancy, including the fault, $\tau$ and $\delta$. The bound also covers $\rho\sqrt{R^{\rm actual}_{ii}R^{\rm actual}_{qq}}$. Use this budget only once.
* The 16 top nodes have ideal equipotential metal landing islands. A finite probe may touch any part of its assigned island through any passive, finite nonzero aggregate complex impedance. An ideal short also works. Parallel microcontacts terminate on this same island. Contact conditions can change independently on every drive. The current source must deliver the prescribed net currents and the sensors draw zero current.

For each of 24 horizontal top edges, inject unit current at its smaller index and withdraw it at its larger one, giving drive $i$. For each of the remaining 14 passive electrodes, let $q$ be its unit vector minus the mean of the 14 passive unit vectors. Record the real part of the voltage paired with $q$, normalized by drive current. The 336 outputs are stacked lexicographically. Voltages on current-carrying pads are discarded. The common gauge vanishes. Every probe adds $Z_p i_p$ to its island voltage, which vanishes when $q_p\ne0$. This structural separation uses equipotential islands. Distributed tissue contacts typically redistribute current across a pad, invalidating this cancellation. Floating islands from broken contacts, compliance limits, finite input impedances, crosstalk and registration across islands require independent checks or budgeted errors.

All transfer resistances use normalized units with $10^9$ integer ticks per unit. The contracts below concern the demeaned passive features. They exclude the drive-pad voltage and do not specify a physical current, frame rate or energy.

## Non-asymptotic certificate

Let $b_e$ be the grounded incidence column, $L=\sum_e g_e b_e b_e^T$, and $X=L^{-1}$, with vertex 63 grounded. All injections sum to zero before grounding. Changing via $h$ by multiplier $u$ gives the exact inverse

$$
X_u=X+\beta Xb_hb_h^TX,\qquad
\beta=\frac{-g_h(u-1)}{1+(u-1)p},\qquad p=g_h b_h^T Xb_h\in(0,1).
$$

The code checks the inverse product and $0<p<1$ with integers. The bare response $\tau q^TX_ui$ is bilinear in $(\tau,\beta)$. The decreasing function $\beta(u)$ ranges between its endpoint values. Hence the **entire multichannel response** is a convex combination of four shared corners, using the product of the linear interpolation weights. Each corner receives a vector of uncertainty radii. Corner order is low $u$ with low then high $\tau$, followed by high $u$ in the same order.

For arbitrary bond errors, put $\Delta=\sum_e\delta_e g'_e b_e b_e^T$ and $K=X_u^{1/2}\Delta X_u^{1/2}$. Because $-\eta X_u^{-1}\preceq\Delta\preceq\eta X_u^{-1}$, the spectral norm of $K$ is at most $\eta$. The identity $(I+K)^{-1}=I-K+K^2(I+K)^{-1}$ gives an exact first-order term and an explicit remainder. Write $F_{ed}=b_e^TX_ud$ and $R_{dd}=d^TX_ud$. The total transfer error, including the extra discrepancy, is bounded by

$$
\tau\left[\eta\sum_e g'_e |F_{ei}F_{eq}|+
\frac{\eta^2+\rho}{1-\eta}\frac{R_{ii}+R_{qq}}2\right].
$$

Indeed, Cauchy-Schwarz bounds the remainder by the geometric mean of the energies times $\eta^2/(1-\eta)$, and the actual graph energies are at most $\tau/(1-\eta)$ times their unperturbed values. The envelope uses independent endpoint maxima for $|F_{ed}|$ and for the energy sum, all affine before absolute values. On the fault via, use bare drops multiplied in the product by $g_hu/[1+(u-1)p]^2$. Its maximum occurs at $(1-p)/p$ clipped to the band. The resulting bound grows linearly with $\tau$, so interpolating its four corner values covers all interior parameters.

The file envelope.py computes the grounded rational inverse by fraction-free elimination and checks it by multiplication. It rounds absolute drops and energy sums **up** at resolution $10^{-7}$, the effective via weight up to an integer, and all radii outwards to integer transfer ticks. A tick is added to each radius for rounding its center. The weighted first-order sum has a checked int64 upper bound. Exact Python integers handle large products. The largest enclosed magnitude is 34,006,086 ticks. The largest bound on the actual sum of the two energies is below 0.581216.

## From signal tubes to executable decisions

Let $Y_{hc},E_{hc}$ denote the integer centers and radii. The clean signal lies in the convex hull of the four boxes. A further one-tick error per output allows ADC rounding. Each scan uses one of two alternative noise contracts.

1. In RMS mode $\|n\|_2\le a\|v\|_2$ where $v$ is the true clean passive signal and $a=10^{-D/20}$. This includes coherent, channel-correlated errors. In peak mode $\|n\|_\infty\le a\cdot40{,}000{,}000$ ticks. Peak mode is relative to full scale. The two budgets are separate.
2. Put $S_{hc}=\lceil\|Y_{hc}\|_2\rceil+\lceil\|E_{hc}\|_2\rceil$. By the triangle inequality and convexity, a valid continuous RMS outer set is

$$
\mathcal O_h(a)=\operatorname{conv}\bigcup_c
\left(Y_{hc}+[-E_{hc}-1,E_{hc}+1]+aS_{hc}\mathbb B_2\right).
$$

For any corner mixture, the actual noise norm is bounded by the same mixture of the four noise radii. Euclidean balls add by adding radii, proving containment. In peak mode replace the ball by a box of the full-scale noise radius.

For a pair of hypotheses, choose an integer vector $w$ and compute the interval of possible $w^Ty$ under each hypothesis. Its upper endpoint in RMS mode is bounded by the largest over corners of

$$
w^TY_{hc}+|w|^T(E_{hc}+1)+\lceil aS_{hc}\rceil\lceil\|w\|_2\rceil.
$$

For a lower bound negate $w$ and the result. Peak mode uses $\lceil 40{,}000{,}000 a\rceil\|w\|_1$ in the last term. The executable rounds $a$ up to parts per billion by integer exponent comparisons. It rejects a candidate only outside its **closed** interval. Every pair receives one test. Correct containment implies the true candidate survives. Strict separation for every pair then makes the survivor unique. At higher noise, the surviving sites are returned if all survivors agree on a class. An empty set, mixed classes or a missing model contract gives INDETERMINATE. The contract flag cannot discover unmodeled states from the data.

The interval checker caps $\|w\|_1$ at 20 million, $|y_l|$ at 100 million ticks, all centers and radii at 40 million, and $a$ at 0.01. Consequently each measurement dot product is bounded in magnitude by $2\cdot10^{15}$, squared norms of centers or radii by $336(4\cdot10^7)^2$, and all support operations fit signed 64-bit integers. The input cap exceeds the worst permitted clean response plus noise. The checks assume intact code, validated immutable tables and normal Python operation. No Lean verification of this Python implementation is claimed.

## Exact first contact of the convex outer sets

The normalized-distance optimization in cuts.py only **proposes** directions. The separate tight.py proves the optimal critical radius of the continuous RMS outer sets with rational arithmetic, independent of solver success or precision.

For one pair, stack four centers from the first class and the negatives of four from the second into $V$. Stack their eight radius vectors plus one tick into $D$, and their signal bounds into $U$. Take a nonnegative integer vector $z$ whose first and last four entries have equal positive totals. Write

$$
p=z^TV,\quad b=z^TD,\quad
w=\operatorname{sign}(p)\odot (|p|-b)_+,\quad d=z^TU.
$$

Dividing both halves of $z$ by their common mass supplies feasible corner weights. The shortest difference between the two resulting uncertainty boxes is $w$ divided by that mass, by coordinate clipping. The sum of their noise radii is $ad$ divided by the same mass. Thus the two sets intersect at $a=\|w\|_2/d$. Conversely let $f=Vw-D|w|$. The checker verifies the 16 integer inequalities

$$
d(f_i+f_j)\ge\|w\|_2^2(U_i+U_j),\qquad 0\le i<4\le j<8.
$$

They imply strict separation in direction $w$ for every smaller $a$. Four symmetry-related pairs attain exactly the same rational squared threshold. All other 4,652 pairs have directly verified separation through 0.004708074. The global value is

$$
a_*^2=\frac{3794112952145582358452504016927921536}
{308997812851382500421181173238847744708825},
\qquad a_*\approx0.00350410753317.
$$

The executable's sufficient 0.003504030 is slightly smaller due to integer rounding. The certificate concerns closed convex enclosures in continuous observation space. Their first contact need not occur at an integer ADC code or a physically realizable state.

## Actual collisions and the remaining gap

The script collisions.py separately constructs nominal graph worlds with allowed per-bond tolerances, without the extra discrepancy. It checks inverse products and midpoint error inequalities by integer arithmetic. For signals $x,y$, the same analog record $(x+y)/2$ is possible in both worlds whenever $\|x-y\|_2/(2\min(\|x\|_2,\|y\|_2))\le a$. Equal analog records also have equal quantizations.

| Hypothesis pair | Different admissible states | Sufficient relative RMS error for ambiguity |
| --- | --- | ---: |
| 54 and 70 | Shunts at (1,1,0) and (1,1,1) | 0.005737270 |
| 0 and 38 | Intact and loss at (1,1,2) | 0.007333074 |

Only the specified passive outputs participate. An alternative experiment might distinguish these worlds. The exact verification reads the data in pairs.json, whose scale for all conductance multipliers, perturbations and resistance scales is one million.

## Independent forward check

The forward code physical.py stamps a 224-node complex circuit and solves by sparse LU separately for each drive. The inverse uses a 64-node real circuit, one rational inverse and rank-one updates. The truth subdivides each nominal branch into two series segments with a random resistance split. It also adds **72 omitted diagonal bonds** of conductance up to $4.9\cdot10^{-5}g_z/\tau$ across the 36 sheet squares. This changes the terminal graph. Four parallel microcontacts per pad have aggregate impedance magnitudes from 0.01 to 1 or 10 with phases between $-\pi/3$ and zero, resampled for every drive.

For any square the sum of the two squared diagonal drops is at most the sum of the four squared perimeter drops, since the difference is a squared alternating sum. Every sheet edge borders at most two squares. Thus the added Laplacian is positive and at most $2(4.9\cdot10^{-5})/(1-\eta)$ times the actual graph Laplacian in quadratic-form order. This number is below $\rho$. Inversion and Cauchy-Schwarz imply the stated transfer discrepancy bound, so the omitted bonds fit inside the reserved budget. These checks use the same coupon design as the inverse. They test a distinct forward implementation and bounded mismatch, without demonstrating generalization to unknown topologies.

There are 291 circuits. Each hypothesis gets a lower-endpoint case with 100-fold contact spread, an upper-endpoint case with 1,000-fold spread and one interior draw with 1,000-fold spread. Endpoint tests randomly assign extreme bond errors. The maximum measured KCL residual was $1.43\cdot10^{-14}$ or less. For each of seven noise levels and two contracts, the runs use two error directions. The targeted direction points along the assigned test toward the nearest rival interval in the relevant normalized projection, with random signs on zero weights in peak mode. It is a stress test with knowledge of the true ID. No claim of a worst-case perturbation follows from that choice.

| RMS SNR | Unique ID under isotropic noise | Unique ID toward rival | Class only toward rival | Abstentions toward rival |
| ---: | ---: | ---: | ---: | ---: |
| 60 dB | 291 | 291 | 0 | 0 |
| 55 dB | 291 | 291 | 0 | 0 |
| 50 dB | 291 | 291 | 0 | 0 |
| 48 dB | 291 | 291 | 0 | 0 |
| 45 dB | 291 | 261 | 30 | 0 |
| 42 dB | 283 | 204 | 76 | 11 |
| 40 dB | 255 | 153 | 119 | 19 |

The 8,148 judgments reuse the same 291 underlying circuits. No judgment lost the true hypothesis. Across both modes, the observed decision median was 1.086 ms, p95 1.414 ms and maximum 10.250 ms, including verdict assembly. The timers exclude acquisition, demodulation, ADC preparation, offline construction, loading and validation of the tables. These are host benchmarks with no worst-case execution-time guarantee.

## Reproduction

Tested with Python 3.12, NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0. From this directory, normal Python with assertions enabled checks the existing files. The first command rebuilds the complete rational atlas and compares it to the archived arrays. No numerical optimizer runs in any of the three commands.

~~~bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python verify.py
python tight.py
python collisions.py
~~~

To repeat the independent experiment in a working copy, the next commands replace measurements.npz and trials.csv. The saved arrays include complex raw probe voltages, contact impedances, channel indices, clean passive data, residuals and a metadata matrix with columns seed, ID, impedance spread, common scale and multiplier. Sampled noise is regenerated from fixed seeds. Timing values vary.

~~~bash
python physical.py
python experiment.py
~~~

To regenerate proposed cuts and witness files from scratch, run the following in a working copy. Different optimizer versions may return different cuts or faces. Run all checks again after any change.

~~~bash
python envelope.py
python cuts.py
python tight.py --propose
python collisions.py --propose
python verify.py
~~~

A minimal decision on a stored synthetic record follows. The explicit flag declares that the experiment satisfies the stated contract. A hardware implementation would need to establish that separately.

~~~python
import numpy as np
from decide import Cuts
A = dict(np.load('atlas.npz'))
C = Cuts(A, np.load('directions.npz')['rms'])
keep = C.rule('rms', 50)
v = np.load('measurements.npz')['truth'][54].real
ids = keep(np.rint(1e9*v).astype(np.int64), contract=True)
print(ids, C.verdict(ids))
~~~

# Minimum drive count on the four-layer via coupon

**Three drives suffice at 60 dB. Four suffice at 50 dB.** These counts are minimal for full identification of the 97 continuous convex outer sets among all fixed subsets of the 24 top nearest-neighbor drives, with the same 16 electrodes, sensing arrangement, scale, process and model-discrepancy allowances as the stack experiment. All 4,656 hypothesis pairs separate. The lower bounds apply to these enclosures. A narrower physical family, other current choices or adaptive experiments could require fewer drives.

| Nominal test | Source to sink, zero-based top pad indices | Outputs | Relative RMS error certified by integer cuts | Sufficient SNR rounded up |
| --- | --- | ---: | ---: | ---: |
| 60 dB | 1 to 2, 8 to 9, 10 to 11 | 42 | 0.002893940 | 50.771 dB |
| 50 dB | 2 to 6, 4 to 5, 9 to 13, 10 to 11 | 56 | 0.003555472 | 48.983 dB |

For each drive in order, take all 14 remaining pads in increasing order and subtract their mean. The power convention is the relative Euclidean norm of error to the clean retained signal. The guarantee starts from the true SNR of the retained channels. Discarding other channels changes the relative noise budget. With a global relative-error model, adding channels can increase the adversary's absolute error allowance even in a previously observed channel. This explains how the four-drive bound can be slightly stronger than the full 24-drive bound.

## Proof and scope

Use the response enclosures, notation and integer arithmetic of ../stack/README.md. Restrict centers and error vectors to the chosen channels, re-evaluate each signal norm upper bound $S$ on precisely those channels, and optimize fresh integer separating directions. Zero embedding into the original arrays implements the same restriction since all unused weights are zero. The code checks the norm equality explicitly. The decision only multiplies the retained columns. For each protocol, verify.py performs strict integer interval separation tests, checks all 388 corner inputs and replays the retained channels on 291 independent-solver circuits with fresh isotropic errors. All 291 produced the unique true ID for each protocol at its stated test level. These reuse the stored 24-drive truth draws. Neither acquisition nor re-simulation is timed. The measured decision p95 was 0.294 ms or less for three drives and 0.385 ms or less for four.

For lower bounds, overlap.json gives one hypothesis pair and eight nonnegative integer corner weights for each of the 24 singletons, 276 pairs and 2,024 triples. The two halves of each weight vector have the same positive total. Let $p$ be the difference of the weighted centers, $b$ the sum of both weighted radius vectors with one additional tick per corner, and $s$ the total weighted signal bound. Dividing by the common mass gives a pair of admissible mixtures. The two boxes plus their respective noise balls intersect whenever

$$
\sum_l \max(|p_l|-b_l,0)^2 \le a^2s^2.
$$

The test is exact by squaring and cross multiplication. The 24 singleton witnesses intersect at zero noise. Every pair has a witness through 0.000983108 or less, within 60 dB. Every triple has a witness through 0.002907370 or less, within 50 dB. The empty experiment trivially has no separating observations. With the positive results this proves the restricted minima.

The script optimal.py also proves the three-drive design **maximizes the first-contact radius among every subset of at most three drives**. It solves rational stationarity systems on proposed active faces and then checks the matching primal and dual conditions in ../stack/tight.py. The exact squared outer-set thresholds for the chosen three- and four-drive experiments are respectively

$$
\frac{1803760358204594197664519}{215373555998020548871312675080}
\quad\text{and}\quad
\frac{2434109350512254522047651}{192548543043527140176083286504}.
$$

Thus the enclosure first contacts occur at approximately 50.7701354 and 48.9820015 dB. Every other subset of at most three drives has an intersection at or below the three-drive threshold by direct witness checking. No four-drive optimality claim is needed. The slightly more conservative executable numbers reflect upward integer rounding.

## Replay

From this directory with the sibling stack folder present, run the following with assertions enabled.

~~~bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B ../stack/verify.py
python -B verify.py
python -B optimal.py
~~~

The first command independently rebuilds and verifies the common rational atlas. The others check the supplied sparse witnesses. design.py with argument 0, 3 or 4 regenerates the overlap witnesses or either set of integer directions in a working copy. Solver variations can change the proposals. Rerun all checks after any change.

For a synthetic example, use the explicit model contract only within the established assumptions.

~~~python
import numpy as np
from verify import Protocol, STACK
A = dict(np.load(STACK/'atlas.npz'))
P = Protocol(A, 4)
keep = P.rule(50)
v = np.load(STACK/'measurements.npz')['truth'][54].real[P.I]
ids = keep(np.rint(v*1e9).astype(np.int64), contract=True)
print(ids, P.C.verdict(ids))
~~~

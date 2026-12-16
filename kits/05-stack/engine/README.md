# Decision specification

All high-tone quantities are complex pressures normalized by a common acoustic incident scale. Store IQ as two integers in millionths. Thickness is integer nanometres and the low-tone datum is the signed real part of the Cu-over-Al mean velocity ratio in millionths. The map from the two faces to these inputs is an instrument obligation. Do not substitute raw network analyzer coefficients. All arrays are ordered Cu end first. Bit 0 indicates leaf 1.

* `full` assumes only the specified full-area films or none. Provide the two same-side returns from opposite excitations. An omitted thickness or slow coordinate is ignored, which can only enlarge the survivor set. The low channel is certified for 11 and 13 only. Other candidates cannot be vetoed on that basis.
* `patch` assumes one pressure-continuous plane or none in a four-leaf solid stack. Supply pairs of same-shot outgoing mode coefficients at both ends. Both shots must refer to the same defect plane. The optional mode keyword is either '11' or '20'. Every mode needs its own incident contamination and metrology test.
* `combined` permits either of these four-leaf families. It screens the thickness before selecting a branch. It cannot authorize a quiet, fully intact verdict against arbitrary silent releases. Mixed full and partial defects, unknown thickness growth, or unrelated parasitics can fall outside this union.
* Flags default to false. Instrument qualification means that all indicated physical, numeric and sensing preconditions are established by independent means. The closure flag means that the indicated family is exhaustive. Setting either on unqualified data destroys the argument. None of the proposed equipment has been qualified here.

## Demonstration with synthetic, normalized inputs only

From this directory run the following snippet. It fixes the same high-tone reading and length and changes only the low-frequency reading.

~~~python
from readout import combined
record = dict(mean=((-328172,915730),(-991906,126432)),
              gauge_ok=True, mean_ok=True, slow_ok=True, closed=True, db=40)
for q in (None, -1806607, -924802, -1330000):
    print(combined(998200, slow_ppm=q, **record))
~~~

The outcomes are ambiguous, unique 11, unique 13 and outside. The last value lies between the two approved bands. A threshold-only decoder would silently assign it to one side.

## Return statuses

* UNIQUE names one surviving label in a closed qualified family.
* AMBIGUOUS returns unresolved alternatives. Zero is the no-film or no-plane label for the selected branch.
* OUTSIDE means no allowed explanation passes. This can also occur on instrument failure.
* INVALID, NEED_MODE or NEED_MEAN withhold a positive verdict. A missing slow coordinate leaves both triples when applicable.
* COMPATIBLE_ONLY withholds a label when model closure was not supplied.

## Evidence

`replay.py` produces `signed.csv` and `patch.csv` by signed perturbation and records microbenchmarks in `speed.json`. `audit.py` checks combined-family routing, the thermal replay and the precise overlaps of the compiled disks at 40 dB. `planar_audit.py` independently checks the decimal archives. `mode_audit.py` checks all complex directions by interval bounds on the residual score. `even.py` tests a separate symmetric release under a different measurement. Its six inconclusive 40 dB inequalities are neither errors nor proofs of a physical collision. Tables contain repeated numerical states, not independent experimental subjects.

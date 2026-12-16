# An independent caliper for full-face gas films

**The conclusion is conditional on mechanical expansion.** A non-contact measurement of the two outer faces can recover the number of full-area, thickness-adding gaps in three or four leaves without a reference specimen. It cannot establish how many hidden interfaces are chemically debonded. A collapsed interface, a gas film replacing existing material at fixed outer thickness, swelling, clamp compression, an unknown casing or a partial-area defect can invalidate the interpretation. Use this only with the specified 10 mm square inert planar witness and an independently established geometric envelope.

## Exact count and its first failure

Use μm in the equations. One leaf contains 11.7 of Cu, 85.2 of anode, 12 of separator, 75.6 of cathode and 16.3 of Al. PET contributes 25 between consecutive leaves. Each of the $N$ cathode/Al interfaces may add one full-face $40\pm2$ gas layer. Every solid thickness including PET can independently vary by ±1%. For an absolute read error at most $E$,

$$
B_N=200.8N+25(N-1),\quad
I_{N,k}=\left[0.99B_N+38k-E,\;1.01B_N+42k+E\right].
$$

The interval is exact under these box constraints. All summands range independently over closed intervals, so every intermediate sum is attainable. No specimen baseline enters $B_N$. At $E=2$ the intervals are as follows.

| Gaps | Three leaves, μm | Four leaves, μm |
|---:|---:|---:|
| 0 | 643.876–660.924 | 867.418–888.982 |
| 1 | 681.876–702.924 | 905.418–930.982 |
| 2 | 719.876–744.924 | 943.418–972.982 |
| 3 | 757.876–786.924 | 981.418–1014.982 |
| 4 | — | 1019.418–1056.982 |

A reading outside every interval or in multiple intervals requires abstention for count alone. The three- and four-leaf families also separate from each other. With common relative solid tolerance $d$, gap halfwidth $r$ and nominal gap $g$, the signed space between consecutive count intervals is $g-2dB_N-(2k+1)r-2E$. Both endpoints increase with count for $0\le r<g$. Thus all counts separate **if and only if**

$$
2E+2dB_N+(2N-1)r < g.
$$

Touching permits a common observation. The following limits are for the scalar observation and the independently variable geometric family. They remain obstructions after adding the indices of the first and last defective leaves alone, since counts $N-1$ and $N$ can share endpoints 1 and $N$ for $N\ge3$.

| Leaves | $B_N$ | Minimum signed gap at $E=2$ | First nonnegative $E$ permitting overlap | Common observation at first overlap |
|---:|---:|---:|---:|---:|
| 3 | 652.4 | 12.952 | 8.476 | 751.400 |
| 4 | 878.2 | 4.436 | 4.218 | 1017.200 |
| 5 | 1104.0 | −4.080 | 0 | 1283.000 |

For four leaves take three maximal gaps and maximal solids, totaling 1012.982, versus four minimal gaps and minimal solids, totaling 1021.418. Opposite 4.218 errors attain the same readout. Five leaves already permit a physical count collision before noise. Four maximal gaps on maximal solids reach 1283.040 and five minimal gaps on minimal solids start at 1282.960. Decrease the first solid sum by 0.040 and increase the second by 0.040 for equality at 1283.000. These common observations also lie on a 40 nm grid with zero origin. The proof uses an error bound including output quantization. A separately specified pre-quantization error may give a different exact threshold.

For $N=4$ and $E=2$, if only the solid tolerance changes it must stay below $55/4391$ (approximately 1.253%). If only the gap halfwidth changes it must be below $18.436/7$ μm. At 5% independent solid tolerance the count guarantee fails. The architecture relies on tightly controlled **total solid thickness**. A tighter guaranteed total can replace the sum of individual worst cases without changing the proof.

## Combining the count with endpoint information

Use one-based indices from the first Cu face. A defect set is encoded by a binary mask with bit zero for leaf 1. For no defects the endpoints are (0,0). If there is one defect its repeated endpoint identifies it. Otherwise, for endpoints $a<b$, there are exactly $\binom{b-a-1}{k-2}$ possible masks, with zero if the lower index is invalid. This follows by choosing the remaining $k-2$ defects from the intermediate sites. Enumerating the masks gives all eight states for three leaves. Four leaves give fourteen singleton states and one two-element ambiguity class.

The two masks 11 and 13, representing $\{1,2,4\}$ and $\{1,3,4\}$, have endpoints (1,4) and count three. At nominal dimensions both produce the exact same thickness, 998.200 μm. Their *entire* scalar intervals are identical. This is an obstruction for the features (first, last, count), even with exact thickness. Other wave features could carry additional information. If the first or last index is uncertain, take the union of masks over every allowed pair. A single unverified estimate must never eliminate alternatives.

## Non-contact instrument and qualification requirements

A candidate is the **Micro-Epsilon thicknessGAUGE C.C-2.5/200**, article 4350127.920. The opposed chromatic-confocal probes measure the outer-face distances differentially. The vendor lists a 2.5 mm measuring range, 40 nm resolution and up to 10 kHz. The tabulated ±0.4 μm figure is a sigma-based result on a certified high-gloss metallic standard. **It does not establish a deterministic ±2 μm bound on this specimen.** A flat, opaque, externally accessible Cu and Al surface is required. The acquisition must be separately qualified, or the guarantee remains disabled.

1. Use a passive, perimeter-supported dry witness. Leave the top and bottom surfaces free of couplant, auxiliary film, adhesive and mechanical probe force during metrology. Preserve the same normal load and gas thickness as in the comparison acquisition. If the other modality changes pressure, temperature or surface layers, qualify the change independently. A sealed case with unknown wall thickness is outside this model.
2. Align opposed sensors to a common normal. Check local tilt ≤0.2° and effective lateral spot mismatch ≤30 μm, with both faces within depth range and valid optical return. For a locally parallel plate under 1.1 mm thick these two effects contribute at most $1100(\sec 0.2^\circ-1)+30\tan 0.2^\circ<0.112$ μm. There is no such bound for unknown local surface steps or nonparallel faces.
3. Use certified **length standards**, never the subject's previous intact measurement. Candidate steel standards for 0.60, 0.80, 1.00 and 1.10 mm are Mitutoyo catalog bases 611901, 611921, 611611 and 611570. Confirm the calibration certificate and finish with the supplier. Use calibrated central lengths and transfer corrections, not nominal labels. Bracket each lot before and after the run. Verify interpolation over the range and separately qualify the optical shift from the standards to both collector finishes on independent artifacts. Out-of-family reflections, saturation or failed reference checks disable decoding.
4. For a commissioning scan take 16 paired readings at each of nine lateral positions, the Cartesian product of −3, 0, +3 mm relative to the panel center. On a qualified fixed stack the count is constant across all sites. A proposed fail-closed consistency gate requires each burst's range ≤2 μm and the range of its nine lower medians ≤4 μm. Intersect the individual count options. A single count must survive. These consistency checks do not establish full-area coverage between sample points. The minimum sample time for 144 outputs at the vendor maximum is 14.4 ms, before travel, settling and calibration. The scalar theorem also holds for one registered position if full-face uniformity and the complete error bound have been established independently.
5. A candidate worst-case budget below allocates absolute ceilings. They are **acceptance criteria to demonstrate**, not achieved values or independent Gaussian standard deviations. A manufacturer's resolution, a repeated-read spread, or a k-sigma calibration interval by itself gives no hard worst-case bound. Unqualified systems must abstain or report statistical results separately.

| Error source at the corrected observable | Maximum absolute contribution in μm |
|---|---:|
| Reference artifact and traceability | 0.15 |
| Residual calibration and interpolation | 0.55 |
| Finish transfer and optical return bias | 0.35 |
| Alignment, registration and face form | 0.30 |
| Fixture state and temperature shift | 0.25 |
| Remaining electronic noise and timing | 0.38 |
| Rounding to nearest 40 nm, if implemented | 0.02 |
| Worst-case sum | **2.00** |

The 0.30 μm geometry allowance must include the ≤0.112 μm alignment term. Sensor rounding is a design requirement on the exported data path. The static solid thickness uncertainty is already in $I_{N,k}$. Mechanical effects already covered by that uncertainty must not be counted a second time. A median retains the 2 μm bound if at least nine of sixteen readings at a fixed site meet it and the physical thickness is fixed during the burst. The two central order statistics then lie inside the closed error interval. No reduction of systematic bias by averaging is assumed.

**Instrument sources**

* [Micro-Epsilon product description](https://www.micro-epsilon.com/measuring-systems/thickness-measurements/thicknessgauge-cc/) and [technical catalog, page 9, model and footnote 2](https://www.micro-epsilon.com/fileadmin/download/products/dat--thicknessGAUGE--en-us.pdf#page=9). The published range, resolution, rate and restricted reference conditions are instrument data. The installed envelope must be tested separately.
* [Mitutoyo dimensional standards catalog, page E-9](https://www.mitutoyo.com/webfoo/wp-content/uploads/E_section.pdf#page=9). Individual steel gauge block identifiers are catalog references. A current certificate, qualified transfer and suitable surface compatibility remain necessary.

## Reproduce the checks

Run from this folder with Python 3.10 or later and assertions enabled.

~~~sh
python -B caliper.py
~~~

The checker uses integer nanometres and rational thresholds. It checks all 24 three- and four-leaf masks at both bounds, all 6,003 covered 40 nm codewords, common count witnesses for three through five leaves and malformed or inconsistent inputs. The continuum coverage comes from interval arithmetic. Grid enumeration is a separate software check. The generated files are verified.json and masks.csv.

~~~python
from caliper import count_options, survivors, robust_panel_count

print(count_options(4, 998200, contract=True))              # (3,)
print(survivors(4, 998200, (1,4), contract=True))           # (11, 13)
print(survivors(4, 998200, (1,4)))                          # ()
print(robust_panel_count(4, [[998200]*16]*9,
                         model=True, metrology=True))     # (3,)
~~~

The flags represent external preconditions. An empty returned tuple means no claim, not zero defects. The singleton tuple (0,) means a covered count of zero full-face thickness-adding gas films. It does not exclude other fault mechanisms.

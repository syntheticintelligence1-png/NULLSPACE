# Reading the decisions

Four separate interfaces are provided. Run with ordinary Python and assertions enabled. No interface senses physical contact area, validates a material lot or establishes that an arbitrary defect belongs to a prescribed dictionary.

## Alloy bench

**fixture.py** consumes four signed int64 NumPy arrays. The first three have one row per rail, positive then negative polarity. They are 100 nV differential ADC counts, signed delivered current in µA with warranted telemetry error at most 10 µA, and source voltage in µV. The last is one power reading per binary guard pattern in units of 10⁻⁹ times the normalized power. For this fixture a guard count is 0.75 nW. Provide fully corrected meter data. A reading exactly on the trip cut of 30000 counts passes.

Set qualified only with independent warrant for all gates, including reference current, actual contact properties, settled linearity, demodulation, telemetry uncertainty, absence of range events and bounded parasitics. The force-path voltage test is an additional screen. At a 100 nV ADC step the total signed count difference divided by three gives the final resistance tick. Signed reversal averages two independently valid readings of the same state. Uncertainty in the thermal residual after reversal must satisfy the fixed budget.

- **INVALID, COMPLIANCE, FORCE_PATH, DELIVERY, OVER_RANGE** denote failed acquisition gates. **GUARD** indicates excess bridge-test power. None gives an intact label.
- **REJECT** excludes the configured code family. **AMBIGUOUS** retains more than one global code assignment.
- By default an eligible match reports **COMPATIBLE_ONLY** when all codes are zero. A nonzero unique match reports **OUTSIDE_NOMINAL** without naming a site. This narrower assertion uses the inclusion of every qualified nominal response in the zero band.
- Only set closed=True when an independent constraint guarantees membership. With this input **UNIQUE** returns the vector of codes. 0, 1, 2 and 3 denote nominal, A, B and AB. Calling locations on the result returns the rail ID, nominal x and y centers, and the two nominal slot endpoints in mm for each selected window. Use actual metrology for physical tolerances. The 16 × 16 test extends the pitch of the drawing. The actual supplied drawing is 8 × 8.
- The fixture test pairs independently drawn material factors and contact states with equal code for opposite signs. Fixed material within a reading pair is a special case. The public demo in the root deliberately hides all matching codes by default.

## Uncoded tungsten screen

**bottleneck.py** implements pages 20–21. Supply a single nonnegative 0.01-unit magnitude tick after calibrated phasor processing. The criterion uses absolute magnitude, so it cannot be applied directly to a real component in the presence of unknown phase. Keep qualified=False unless the instrument, noise, drive and geometry conditions hold including a hard per-channel error no larger than the 40 dB budget. clipped=True suppresses the verdict. A valid match below or at 2520 ticks only gives compatibility. Readings above 2520 exclude the nominal family. The routine has no access to the real device.

Every sensor needs a time-local specific impedance bound for a finite receiver. A bad force contact can prevent valid acquisition. In the via case a 27 nV tick corresponds to 100 µA and 0.27 mΩ. The total fixed budget is 270 nV, including the last half tick, so 256.5 nV remains for demodulator, ADC and other fixed errors. A possible allocation uses a 20-bit per-axis converter spanning ±2 mV, costing less than 2.70 nV in two-axis quantization norm. This leaves 253.8 nV for all other pre-rounding errors. The 2 mV magnitude guard is deliberately stricter than separate per-axis range tests. The script challenges the aggregate bound in both signs. Aperture constraints and material limits are in the paper. The exact first intersection of the two continuous scalar outer bounds allows the cut itself to be optimized. The constant threshold 25.20 is chosen for the five reported dB levels.

## Research routines

**bands.py** uses fractions and integer powers for thresholds. Relative error at integer dB is rounded up to the next part per billion. An offline compiler creates a reusable vectorized rule. It accepts signed integer ticks with an explicit contract and guard. The low-level UNIQUE result is always relative to its supplied code list. A finite cap counts affected rails. For the single-defect test delete AB and set limit=1.

**replay.py** checks the archived volume phasors at two error directions and five levels. It stores raw closed-family answers even for adversarial controls. In trials.csv, truth = −1 designates a control, and assigned = −1 means no unique assignment. The sign is the adverse direction of the measurement perturbation, separate from physical current polarity. The benchmark reuses Cartesian products of independent pillars. Times include Python and NumPy dispatch and vary with load.

**audit.py** checks joint, printed, substrate and tetrahedral results, four-window overlap, resistance thresholds and 1,364 logical patterns against explicit enumeration. The multi-site implementation and the Lean definitions are separate implementations. Their correspondence is tested and reasoned about externally.

**../battery/replay.py** is a separate milliohm compatibility test with its own gates and a two-potential physics model.


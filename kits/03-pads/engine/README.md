# Baseline-free synthetic head replay

Read pages 2–10 of the paper first. These tests use H and I as material labels, N as the control, and two deliberately broad location rows. No medical interpretation has been validated. The shell solver and the enclosure use different meshes, bases and pad approximations. The independent truth records test the decoder without proving that a smooth shell belongs to a voxel class.

## Run from this folder in a working copy

~~~sh
python -B pair.py
python -B replay.py
~~~

Run `python -B atlas.py` before these commands to regenerate the offline enclosures if desired. This involves several sparse 3D solves. Use a separate copy because generation and timing scripts overwrite outputs. Python assertions must remain active.

## What is computed

* **atlas.py** builds a union of 6 mm cells, 20 pads of 12 faces and a balanced 19-column basis. The voxel family is defined by the stored arrays, including every ambiguous interface cell. In grid.npz, pts are cell centers in grid units. The arrays lo and hi indexed by row and frequency use a denominator of 100000 S/m. The tensor or real material must meet (3) on the pulled-back domain with these endpoints. Assume padwise constant area scaling here. The two named sites refer to reference coordinates in mm. The tag cortical denotes the superficial phantom site. A location assertion for these rows also requires the true center to lie within 2 mm on each axis. The broad rows allow reference coordinates in the cube ±120 mm. No geometry or spectrum in an individual truth file is supplied to this algorithm.
* Floating sparse solves propose fluxes and potentials. The code rounds the fluxes, corrects exact balance on a tree, checks normal continuity, and uses tied pad vertices for the lower trial. The energy sums in grams.json use rational entries. The upper and lower forms give boxes in atlas.npz. They include separate real and imaginary components, ordered by frequency, component, drive and passive difference in nanovolts. The two extra ticks in each radius pay for center rounding with slack. The full bounds in the paper retain more joint information than these coordinate boxes.
* **replay.py** compares two acquisition conventions. U has one aggregate error bound on all complex mean-zero terminal voltages. Forming each passive difference can cost up to √2 times that full error budget. Y has a separately imposed aggregate bound on the passive differences themselves. With ε = 10^(−dB/20), clean signal x, and observed y, an error of norm at most ε‖x‖ implies a bound ε‖y‖/(1−ε). The simulation uses this estimate plus digitization slack. Computing norms with floating point here simulates the input interface. A real instrument would need validated upper bounds. The fixed-point decision function expects bounded integer vectors and a supplied error budget. Its default is indeterminate. The explicit flag exercises the mathematical rule in simulation and cannot verify physical assumptions.
* **pair.py** independently analyzes the fixed-contact matrices in truth/operators.npz as exact dyadic inputs. Floating point proposes one drive and an upper radius. Lower ratios and positivity of the upper Gram difference are checked by integer arithmetic. pairs.csv gives 192 brackets with units of 10⁻¹², two per matched pair. This is the all-current experiment. The drifting records use a different protocol.
* **overlap.csv** contains the first common relative radius for each of 192 paired drifting records. **trials.csv** contains every noise replay and the list of retained IDs. **evaluation.json** summarizes all 5,824 replays. **scan_for_lean.txt** and **scan_lean_output.txt** are the exact input and output for one 60 dB U replay. Follow the formal folder instructions and replace example.txt with ../engine/scan_for_lean.txt.

The seven boxes have a common point even at zero noise. This alone diagnoses a weak enclosure. Separate physical ambiguity tests are in the collision folder. The companion finite models have no clinical labels.

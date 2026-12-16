# Finite junctions and moving contact patches

Pages 12–18 give the continuum construction, its rational error budget and the restricted drive minimum. The normalized 4 × 4 × 4 structure uses 64 finite conducting junctions and 144 connectors. The junctions are sufficiently conductive to replace each with a graph node at a bounded cost. Bulk and fault parameters are fixed within each protocol. The contacts may vary per drive. Sensing is passive and the net currents must be delivered.

Run these commands with assertions enabled from this folder in a working copy.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B check.py
python -B short.py
~~~

* **check.py** recomputes the uniform full-face and quarter-face upper bounds for the discrepancy parameter. It also verifies the two physical midpoint witnesses using exact graph solutions from stack/pairs.json and upward bounds on junction energy. The real-valued estimates in check.log are for display. The proof of the trial fields and the surface correction is analytic.
* **offsets.py** regenerates the moved-pad 3D finite element data, using the solid assembly with changed surface mass and mean operators. All top faces have four subfaces. The three groups use one random subface on each junction, three per junction, or a mixture of one, three and four. The same mask is used across drives in each simulation. The analytic bound also allows support changes between drives. offsets.npz stores the masks, features and simulated IDs. The full 24-drive replay is in offsets.csv and offsets.json. To regenerate run `python -B offsets.py` before short.py.
* **short.py** reuses the archived full-face and moved-pad volume simulations. It selects only the prescribed columns for each protocol and re-normalizes errors on those columns. The two error directions are isotropic and toward a nearest competing nominal corner. The selected level is 60 dB for three drives and 50 dB for four. short.csv records every trial and short.json reports the timing distribution. The 2,328 trials come from 582 numerical realizations. The execution time excludes acquisition, synthesis, input conversion, construction of the tests and offline proofs.

The discrepancy term already pays for the finite-junction approximation. It cannot also cover arbitrary new parasitics or production deviations. An area below a quarter of a face, a probe touching a neighbor or a connector, uncontrolled readout loading, or a second fault would need separate treatment.

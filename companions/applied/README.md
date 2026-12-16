# Seven applied research problems

Read Applied-Problems.pdf first. The LaTeX source is included. The links on each research page point to background literature. The proposed questions and numerical tests are identified separately. Nothing here establishes priority or suitability for deployment.

## Check the Lean examples

Use Lean 4.19.0. With elan, the lean-toolchain file selects this version. The code uses only Std. From the extracted folder run

    sh check.sh

Alternatively, run lean MeshBench.lean, lean BellBench.lean and lean Starts.lean individually. See verification.txt for the output of the tested run. The files have no admitted proofs. Selected theorems print their axiom dependencies. The finite checks use kernel reduction. The files also contain propositions that *state* larger research targets, including GridQuestion, SwitchQuestion and PowerImprovement. These have no proof in this package.

* MeshBench.lean checks the current balance for 36 voltage vectors on a 3 by 3 resistor mesh, their three terminal drops for each break, and an exact minimum separation of 56/560 ohm. It includes an integer error bound. The general circuit theory and the impossibility argument for two readings are in the guide.
* BellBench.lean checks one fixed optical circuit using the discrete amplitude formula in the stated model. It checks the scaled matrix, exact arithmetic, normalization and the total success rate. It does not derive the optical rule or optimize over all circuits.
* Starts.lean checks small examples for water networks, switch deadlines, lattice imaging, aperture decomposition and charging. The charging bound is an introductory example.

## Reproduce the grid results

Use Python 3.11 or newer in an environment compatible with the pinned versions. No Lean packages are needed for these computations.

    python -m pip install -r requirements.txt
    python mesh_scan.py --export 3
    python mesh_scan.py 3 20 > new_scan.csv
    python extra_probe.py 20 6 399 > new_optimum.txt

Compare with scan.csv and optimum.txt. The larger exact computations can take several minutes. To run the floating-point search for a candidate followed by rational verification, omit the final two vertex numbers. A tied optimum can give a different pair. To work on a smaller example, use python extra_probe.py 5.

Vertex IDs start at zero and increase by rows. The board has n by n vertices. A reading is the effective resistance between a chosen pair of vertices. Each good edge is one ohm. Exactly one edge is removed and every other edge is unchanged. Readings have separate worst-case absolute error bounds. There is no experimental hardware data here.

The first three pairs are (top left, top right), (bottom left, bottom right) and (top left, one vertex right of bottom left). The control replaces that last endpoint with bottom left. At n = 20 the fourth pair (6,399) joins the seventh vertex of the top row to the bottom right.

The CSV records the side, number of breaks, distinct signatures for the proposed and control layouts, exact minimum infinity-norm gap in ohms, half of that gap as a decimal in ohms, then the endpoints of two breaks attaining the minimum. An error strictly below the half-gap guarantees a unique answer. At equality two closed error boxes touch. The 5,316 scenarios are counted separately within each grid size.

mesh_scan.py uses the inverse of the intact grounded Laplacian and a rank-one update. Its export mode independently solves each damaged network, then prints the common scale, integer voltages, measured drops and scaled minimum gap. The 3 by 3 export is the input to MeshBench.lean.

extra_probe.py computes the minimum gap for the supplied four pairs. To prove an upper bound on any fourth choice, it considers pairs of breaks whose first three readings already differ by at most that gap. For every boundary choice it finds one such pair still within that gap on the fourth reading. The output counts how many choices each witness rules out as a strict improvement. Edge IDs index grid(n) in mesh_scan.py, starting at zero. The optimum is conditional on the first three pairs. Simultaneously optimizing all four is a different problem.

The full 3 through 20 scan and 2,850 fourth-pair comparisons use rational arithmetic in Python, outside Lean. The idealized predictions need independent physical validation, especially for contact resistance, drift and partial damage.

## Rebuild the guide

The PDF is already included. To rebuild it, run pdflatex Applied-Problems.tex twice with a TeX distribution providing the packages in its preamble.

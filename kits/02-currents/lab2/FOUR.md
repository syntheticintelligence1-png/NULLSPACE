# Four passive disks and two matching voltages

Run `python3 four.py` from this directory with the packages in `requirements.txt`. It regenerates `four.txt`. This fixed-body synthetic diagnostic tests one step of a contact correction. It assumes the true body for current design, holds the active contacts fixed, and has no noise. It does not implement a full inverse or demonstrate experimental resolution.

## Question and result

Write W = V1−V2, U1 = V3−V1 and U2 = V4−V1 for the four passive disks. How much can W change between two contact states consistent with the same U1 and U2? The matched test raises contact 3 by 10%, lowers contact 4 by 10% and solves numerically for shifts in contacts 1 and 2 that restore both U readings. The unmatched comparison perturbs only contacts 1 and 2 by +10% and −10%, with no matching. These are different perturbations.

The table gives local slopes log2(previous absolute value / current absolute value) at two successive halvings in the stabilized calculation. The adjustment is the larger of the two relative contact shifts used in matching.

| Contact scale | Radius h | Unmatched W | Matched W | Adjustment |
| --- | ---: | ---: | ---: | ---: |
| 0.08 | 0.00013671875 | 5.989 | 7.135 | 0.999 |
| 0.08 | 0.000068359375 | 5.995 | 7.070 | 1.000 |
| 1.5h | 0.00013671875 | 3.991 | 5.118 | 0.997 |
| 1.5h | 0.000068359375 | 3.996 | 5.059 | 0.999 |

The values are consistent with one additional power of h in W for this example. At the last radius in the full log, about 0.00001709, the matched slopes fall to 6.20 and 4.42. Direct disk quadrature loses accuracy earlier, around 0.00027. Tiny discrepancies below voltage subtraction precision come from a cross-energy identity evaluated on computed fluxes. These are floating-point diagnostics with no certified error bounds.

## Setup

There are 48 circular disks on an 8 by 6 planar array at pitch 0.235, with independent uniform jitter of ±0.014 using NumPy seed 64429. Passive disks 1 through 4 are zero-based indices 20, 26, 21 and 27. The background resistivity is 1.04 in an upper half-space. A sphere centered at (0.072,−0.114,0.402) has radius 0.216 and conductivity ratio 0.37. Initial contact values are the indicated scale times exp(U), with U uniform on [−1,1], seed 511. All quantities are dimensionless. The complete-electrode Galerkin model uses disk degree 6 and spherical degree 9, with six radial nodes and twenty azimuths per disk. Details are in `README.md`.

For each h solve 27 linear constraints on 44 source totals, take the minimum Euclidean norm solution and normalize to unit l1 norm. Balance is the first constraint. At sites 1 and 2 the uniform-source field gradient points along the 90° rotation of the regular W field gradient, with a common proportionality constant. Both the planar Laplacian and its iterate vanish there. At sites 3 and 4 all derivatives of orders one through three vanish. The regular W gradient omits the singular self kernel. The two-by-two matrix of U gradients paired with the rotated W gradients has condition number 2.35 here.

The point constraints use Taylor coefficients evaluated by 40 equally spaced complex samples on circles of radius 0.064 in up to four planar directions. The bi-Laplacian uses the fourth normal derivative. The alternative labeled modes uses disk Zernike projections through degree three on helpers and the linear and quadratic radial constraints on primaries with the same bi-Laplacian. Some of its slopes vary substantially due to cancellation.

## Numerical checks

Eliminate the hidden modes of active disks once. Each changed contact state then needs only a 108-dimensional passive hidden-mode solve. For relative changes t the discrepancy is the sum of z_i t_i / area times the inner product of the original current flux and the changed test flux on each passive disk. The corresponding derivative uses both fluxes from the changed state. The root solver uses these two U derivatives and checks that the maximum residual is below 1e−8 times the unmatched helper perturbation. The residual column reports the numerical matching accuracy.

The stable variant inserts the known low-order constraints when evaluating the incident radial and linear projections. For smooth field f the angular mean at displacement radius r has coefficients Δ^j f / (4^j (j!)²) on r^(2j). The disk projection onto a linear Zernike mode uses the corresponding derivative of each coefficient times h^(2j+1) / ((j+1)(j+2)). Terms are retained through j=10. Only the uniform-source load uses the known constraints. Contact-dependent redistribution remains in the solve.

Below h=0.007 the stable variant also computes passive-to-active hidden couplings by factoring out h^(n+l) for disk degrees n and l, then extrapolating the remaining smooth function in h² from seven radii in [0.007,0.032]. Orthogonality and parity give this factor. A second grid with eight radii in [0.009,0.036] changes matched discrepancies by less than 2e−8 relatively here. Both variants share the rest of the arithmetic. The direct variant in the log keeps ordinary quadrature, allowing comparison before its precision floor.

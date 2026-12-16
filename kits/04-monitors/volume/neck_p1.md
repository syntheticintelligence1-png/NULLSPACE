# A constricted tungsten pillar in bare silicon

Run **python -B neck_p1.py** from a working copy to regenerate neck_p1.csv. It depends on NumPy and SciPy. It does not use the finite-volume generator, axial transfer model, archived signals or decoder tables. This is a separate conforming 3D P1 discretization. All signals in the CSV are noiseless phasors before input gain error, electronics offsets, quantization or software thresholds.

## Geometry

Let a be the pillar width. Use a as length unit, 54 × 10⁻⁹ Ω m as bulk resistivity unit and 54 × 10⁻⁹ Ω m / a as resistance unit. A 2 μm width gives a resistance unit of 27 mΩ. The block occupies [−4.5,5.5]² × [0,24]. Inside [0,1]², the two end units are copper (relative resistivity 1/3.132) and the 22-unit central length is tungsten (relative resistivity 1). Surrounding silicon has absolute resistivity 0.01 Ω m. Silicon and metal meet on the same mesh with continuous potential, without a liner or additional contact resistance. The exterior is insulated except for four pads on copper.

A cut replaces part of the metal by silicon, allowing current both through and around the affected cross-section. This changes the material geometry. No resistance increment is prescribed to the forward solver.

| Case | Region of tungsten replaced by silicon | Minimum W width |
|---|---|---:|
| intact | None | 1 |
| a | x < 5/8, z from 6 to 10 | 3/8 |
| b | y ≥ 3/8, z from 14 to 18 | 3/8 |
| ab | Both a and b | 3/8 |
| severe | x < 3/4, z from 6 to 10 | 1/4 |
| mild | x < 1/4, z from 6 to 10 | 3/4 |

The four end masks match the asymmetric P1 benchmark in p1.md. Their areas are 18/64, 14/64, 15/64 and 10/64 in first force, first sense, last force, last sense order. The specific impedance unit is a times the tungsten resistivity. The following common factors apply to both Cu and W resistivity. Silicon is fixed in all runs.

| Variant | Metal factor | Specific impedance magnitudes | Phases in degrees |
|---|---:|---|---|
| 0 | 1 | 0.1, 100, 1.2, 6 | −30, −50, −18, −8 |
| 1 | 0.95 | 0.1, 100, 0.1, 100 | −30, 0, −30, 0 |
| 2 | 1.05 | 100, 0.1, 100, 0.1 | −30, −45, 0, −10 |

Each array has 1000-fold contact magnitude spread. Every buried interface coincides with a mesh plane. The core spacing in x and y is 1/n. On both sides of each transverse axis the silicon spacings outward from the metal are (0.125, 0.375, 1, 3) at n=8 and (0.0625, 0.1875, 0.5, 1.25, 2.5) at n=16. Axial spacing is 1/n within each cap and within half a unit of the four window boundaries, and 4/n elsewhere.

## Finite element formulation

Split each rectangular cell into the six tetrahedra given by monotone coordinate paths between opposite corners. A linear interpolant has a constant gradient on each path simplex. Each component is the change along its axis edge divided by its length. The exact stiffness contribution is therefore the sum of the three edge-difference quadratic forms weighted by conductivity times tetrahedron volume divided by squared edge length. The code collects repeated edges before sparse assembly. This construction retains all six tetrahedra and their actual dimensions.

End triangles use the consistent linear surface mass matrix with diagonal twice the off-diagonal, applied to the difference between nodal voltage and the common metal potential. There are four additional metal unknowns. Fix a central bulk node to zero. The complex sparse factorization solves the full weak equations for force and sense current columns. From the two-port matrix Z, the open transfer is Z₂₁ and the transfer with differential input resistance H=100000 is Y=Z₂₁/(1+Z₂₂/H). For one unit of drive current the required source voltage is Z₁₁−Z₁₂Y/H. The complex open, loaded and compliance columns have suffixes re and im. The loaded_abs column is |Y|. The residual is the maximum absolute nodal or terminal imbalance over both starting columns and the loaded combination, with the input resistor included in the final balance.

## Results

Voltage magnitude per unit actual force current, expressed in normalized resistance units. The first mesh contains 24,565 bulk nodes and 129,024 tetrahedra. The second contains 123,201 bulk nodes and 681,408 tetrahedra.

| Case | n = 8, variant 0 | n = 8, variant 1 | n = 8, variant 2 | n = 16, variant 0 |
|---|---:|---:|---:|---:|
| intact | 22.329319 | 21.054330 | 23.522958 | 22.324622 |
| a | 29.686942 | 27.991818 | 31.273406 | 29.735607 |
| b | 29.686942 | 27.991819 | 31.273406 | — |
| ab | 37.042452 | 34.927421 | 39.021512 | 37.144438 |
| severe | 35.401349 | 33.380120 | 37.292689 | — |
| mild | 23.764122 | 22.407180 | 25.034390 | — |

A dash indicates no run. Magnitude changed by less than 0.28% in each of the three matched refinements, using the finer value as denominator. The two single necks have nearly identical signals despite occupying different layers. A scalar excess-resistance screen cannot assign depth from these examples. The 3/4-width mild case can still return a nominal-compatible reading. Numerical changes near the constriction are larger than in a straight homogeneous rail because current crowds at its corners. This mesh comparison is a sensitivity study, with no rigorous discretization-error bound. No healthy scan is subtracted.

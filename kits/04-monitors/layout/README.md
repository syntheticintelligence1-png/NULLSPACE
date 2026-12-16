# Two different hardware concepts

## Alloy prototype for quotation

Start with Coupon-Spec.pdf and ../materials/README.md. No device was built or measured. In particular the Ni wetting, absence of taper, current spreading, effective contact area, leakage and per-channel error budgets require laboratory qualification. The output is a mechanical and metrological proposal. Electronic source, switch and sprung probe assemblies have specifications without shop drawings or circuit-board routing.

All mechanical dimensions are in millimetres. Nominal alloy locations use the same 0 to 48 axial datum on the two drawing formats. Code 1 switches the first window, 2 switches the second, and 3 switches both.

| File | Contents |
| --- | --- |
| guide.step and guide.dxf | Manufacture two unloaded insulating guides. The flat profile uses nominal sharp corners. Refer to the corner limit on drawing 2. |
| rail_0.step through rail_3.step | Each rail is centered at the origin in x and y. There are seven metal solids and eighteen joint sublayers. Material assignments by z are in cut.csv. |
| rack_8x8.step | A mechanical envelope and sample assignment. Both guide plates and 64 pillars are modeled. Each joint is a single solid here. Spacers, fasteners and probe heads are specified separately. |
| probe_world.dxf | The LAND_MAX layer gives admissible areas. FORCE and SENSE give the nominal shoe outlines. Both faces share world coordinates. |
| cut.csv and metal_counts.csv | Per-variant axial endpoints and counts for 64 pillars. Add machining allowance before final finishing. |
| pins.csv and guard.csv | Pin order and six binary power tests. A one denotes the upper bus and a zero the lower bus. |
| placement.csv | Build assignment. For blinding, keep the key outside the scoring workflow and have the build operator randomize the complete columns and record the permutation separately. The published arrangement is deterministic. |

The 0.750 × 2.000 mm landing boxes are masks on continuous bare copper, intersected with the actual face. The 0.50 × 1.50 mm shoes centered at ±0.625 leave a 0.125 mm nominal lateral margin. A fixture positional allowance of 0.10 mm includes registration, aperture play, shoe manufacture and rail alignment. Verify with a loaded gauge. Flag footprints outside masks even if a resistance seems plausible. Pads refer to the effective energized areas. An apparent mechanical area does not establish the electrical model.

Use four independent pins per site. Phase G and Phase K must be mutually exclusive, with break-before-make isolation. The guard head applies all 64 binary levels simultaneously. The through fixture uses one floating force path and a separate passive differential input. On the feedback path include every series term in the load budget. Count real bus power at the source-side terminals of the intended series paths. Use the measured voltage difference and uncertainty when normalizing. Never interpret an invalid range check as a passed guard. For the 0.750 Ω link challenge the complete path budget includes all leads. Use lower link resistance or certify a conservative recalculated path limit if fixture resistance consumes the nominal slack. Do not release the blind results as calibrated metrology before obtaining traceable evidence for every gate.

## Micron-scale W study

The file witness.gds uses micrometres and a 1 nm database unit. It describes a 160 × 160 µm square of silicon with 64 addresses, 20 µm pitch and 2 µm square pillars. Axial depth is specified by layer, separate from the alloy build. All polygons use datatype zero.

| Layer | z in µm | Meaning |
| --- | --- | --- |
| 99 | 0–48 | Silicon envelope. Subtract the appropriate metal slice at each z. |
| 1 | 0–2 | Full copper terminal |
| 2 | 2–12 | Full tungsten |
| 3 | 12–20 | W with optional 0.75 µm surviving width on the high x side |
| 4 | 20–28 | Full tungsten |
| 5 | 28–36 | W with optional 0.75 µm surviving width on the low y side |
| 6 | 36–46 | Full tungsten |
| 7 | 46–48 | Full copper terminal |
| 10 and 11 | 0 | Force and sense footprints on the first end |
| 20 and 21 | 48 | Force and sense footprints on the last end |

witness_sites.csv is a simulation key. The neck variants use area removal, with no change in tungsten grade or prescribed resistance increment. Asymmetric partial contacts in the separate simulations are subsets of these stripes. The test predicts a pillar flag, never a distinction between A and B based on magnitude. The model assumes independently floating unaddressed electrodes and metal-free silicon around each pillar. No redistribution layer, wafer process flow, oxide interface, design-rule check, package escape or foundry release is provided. The GDS contains reference slices, not a sequence of lithography masks.

In a separate Python environment install layout/requirements.txt. Run build.py for mechanical files and witness.py for the GDS. Both re-import the generated geometry. CAD checks cover counts, areas, disjointness or volumes as appropriate. These checks cannot establish manufacturing feasibility.

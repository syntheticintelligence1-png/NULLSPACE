# Lean 4.19.0 · source index

The five main projects contain **87 core modules**. The seven kits together contain **96 distinct Lean files**, including the Paper 3 executable. Each name links directly to the source. Read the [scope notes](SCOPE.md) before interpreting a successful build.

## Rebuild one project

Use a clean copy. The formal projects are separate packages and some module names recur. Run the checker in the directory shown. With elan, Lake, Git, Python 3 and network access for the pinned dependencies, for example

```sh
cd kits/05-stack/formal
lake update
lake exe cache get
lake env python3 check.py
```

Use the local checker named under each project. Its sibling log records the supplied run. A prepared matching Mathlib cache can also be provided on LEAN_PATH. The three introductory files use the standard library and have their own shell checker. Toolchains and compiled caches are excluded.

## Resistor grids

[`kits/01-grid/formal`](../kits/01-grid/formal) · [`build.py`](../kits/01-grid/formal/build.py) · [transcript](../kits/01-grid/formal/check.log)

[AllSizes](../kits/01-grid/formal/AllSizes.lean) · [BarrierCode](../kits/01-grid/formal/BarrierCode.lean) · [Blind](../kits/01-grid/formal/Blind.lean) · [Block](../kits/01-grid/formal/Block.lean) · [Bridge](../kits/01-grid/formal/Bridge.lean) · [Carrier](../kits/01-grid/formal/Carrier.lean) · [Center](../kits/01-grid/formal/Center.lean) · [CenterFinish](../kits/01-grid/formal/CenterFinish.lean) · [CenterPhysical](../kits/01-grid/formal/CenterPhysical.lean) · [Complete](../kits/01-grid/formal/Complete.lean) · [Contact](../kits/01-grid/formal/Contact.lean) · [Correct](../kits/01-grid/formal/Correct.lean) · [CosDiff](../kits/01-grid/formal/CosDiff.lean) · [Cost](../kits/01-grid/formal/Cost.lean) · [Coupling](../kits/01-grid/formal/Coupling.lean) · [DCT](../kits/01-grid/formal/DCT.lean) · [Decode](../kits/01-grid/formal/Decode.lean) · [Detours](../kits/01-grid/formal/Detours.lean) · [Drift](../kits/01-grid/formal/Drift.lean) · [Energy](../kits/01-grid/formal/Energy.lean) · [Expansion](../kits/01-grid/formal/Expansion.lean) · [Four](../kits/01-grid/formal/Four.lean) · [Green](../kits/01-grid/formal/Green.lean) · [Grid](../kits/01-grid/formal/Grid.lean) · [Mirror](../kits/01-grid/formal/Mirror.lean) · [Modes](../kits/01-grid/formal/Modes.lean) · [Moments](../kits/01-grid/formal/Moments.lean) · [Noise](../kits/01-grid/formal/Noise.lean) · [OnePower](../kits/01-grid/formal/OnePower.lean) · [PackedPhysical](../kits/01-grid/formal/PackedPhysical.lean) · [Packing](../kits/01-grid/formal/Packing.lean) · [Pade](../kits/01-grid/formal/Pade.lean) · [Pairs](../kits/01-grid/formal/Pairs.lean) · [PathOrder](../kits/01-grid/formal/PathOrder.lean) · [Powers](../kits/01-grid/formal/Powers.lean) · [Rates](../kits/01-grid/formal/Rates.lean) · [Scaling](../kits/01-grid/formal/Scaling.lean) · [Single](../kits/01-grid/formal/Single.lean) · [SingleUpper](../kits/01-grid/formal/SingleUpper.lean) · [TransferUpper](../kits/01-grid/formal/TransferUpper.lean) · [Two](../kits/01-grid/formal/Two.lean) · [TwoDrift](../kits/01-grid/formal/TwoDrift.lean) · [TwoOrder](../kits/01-grid/formal/TwoOrder.lean) · [Universal](../kits/01-grid/formal/Universal.lean)

## Two currents

[`kits/02-currents/formal2`](../kits/02-currents/formal2) · [`build.py`](../kits/02-currents/formal2/build.py) · [transcript](../kits/02-currents/formal2/check.log)

[ContactBox](../kits/02-currents/formal2/ContactBox.lean) · [Diagonal](../kits/02-currents/formal2/Diagonal.lean) · [Finite](../kits/02-currents/formal2/Finite.lean) · [Material](../kits/02-currents/formal2/Material.lean) · [Profile](../kits/02-currents/formal2/Profile.lean) · [Stability](../kits/02-currents/formal2/Stability.lean) · [TwoDrives](../kits/02-currents/formal2/TwoDrives.lean)

[`kits/02-currents/certcheck`](../kits/02-currents/certcheck) · [`build.py`](../kits/02-currents/certcheck/build.py) · [transcript](../kits/02-currents/certcheck/check.log)

[Data191](../kits/02-currents/certcheck/Data191.lean) · [Design191](../kits/02-currents/certcheck/Design191.lean) · [Inverse191](../kits/02-currents/certcheck/Inverse191.lean)

[`kits/02-currents/crowdcheck`](../kits/02-currents/crowdcheck) · [`check.py`](../kits/02-currents/crowdcheck/check.py) · [transcript](../kits/02-currents/crowdcheck/check.log)

[Confluent](../kits/02-currents/crowdcheck/Confluent.lean)

[`kits/02-currents/adaptivecheck`](../kits/02-currents/adaptivecheck) · [`build.py`](../kits/02-currents/adaptivecheck/build.py) · [transcript](../kits/02-currents/adaptivecheck/check.log)

[AlgebraicFit](../kits/02-currents/adaptivecheck/AlgebraicFit.lean) · [Gain](../kits/02-currents/adaptivecheck/Gain.lean) · [Transcript](../kits/02-currents/adaptivecheck/Transcript.lean)

## Finite pads

[`kits/03-pads/formal`](../kits/03-pads/formal) · [`check.py`](../kits/03-pads/formal/check.py) · [transcript](../kits/03-pads/formal/check.log)

[Bridge](../kits/03-pads/formal/Bridge.lean) · [Collision](../kits/03-pads/formal/Collision.lean) · [Decision](../kits/03-pads/formal/Decision.lean) · [Oracle](../kits/03-pads/formal/Oracle.lean) · [Perturbation](../kits/03-pads/formal/Perturbation.lean) · [Run](../kits/03-pads/formal/Run.lean) (executable) · [Spectral](../kits/03-pads/formal/Spectral.lean) · [Strips](../kits/03-pads/formal/Strips.lean)

## Coded monitors

[`kits/04-monitors/formal`](../kits/04-monitors/formal) · [`check.py`](../kits/04-monitors/formal/check.py) · [transcript](../kits/04-monitors/formal/check.log)

[Bottleneck](../kits/04-monitors/formal/Bottleneck.lean) · [Completeness](../kits/04-monitors/formal/Completeness.lean) · [Examples](../kits/04-monitors/formal/Examples.lean) · [Fields](../kits/04-monitors/formal/Fields.lean) · [Guard](../kits/04-monitors/formal/Guard.lean) · [Instrument](../kits/04-monitors/formal/Instrument.lean) · [Interval](../kits/04-monitors/formal/Interval.lean) · [Limits](../kits/04-monitors/formal/Limits.lean) · [Polarization](../kits/04-monitors/formal/Polarization.lean) · [Production](../kits/04-monitors/formal/Production.lean) · [Receiver](../kits/04-monitors/formal/Receiver.lean)

## Through the stack

[`kits/05-stack/formal`](../kits/05-stack/formal) · [`check.py`](../kits/05-stack/formal/check.py) · [transcript](../kits/05-stack/formal/check.log)

[Acoustic](../kits/05-stack/formal/Acoustic.lean) · [Aperture](../kits/05-stack/formal/Aperture.lean) · [Chain](../kits/05-stack/formal/Chain.lean) · [Decision](../kits/05-stack/formal/Decision.lean) · [Fractional](../kits/05-stack/formal/Fractional.lean) · [Image](../kits/05-stack/formal/Image.lean) · [Overlap](../kits/05-stack/formal/Overlap.lean) · [Patches](../kits/05-stack/formal/Patches.lean) · [Pipeline](../kits/05-stack/formal/Pipeline.lean) · [Slow](../kits/05-stack/formal/Slow.lean) · [Vertices](../kits/05-stack/formal/Vertices.lean)

## One-face companion

[`companions/one-face/formal`](../companions/one-face/formal) · [`build.py`](../companions/one-face/formal/build.py) · [transcript](../companions/one-face/formal/check.log)

[Commute](../companions/one-face/formal/Commute.lean) · [CornerJets](../companions/one-face/formal/CornerJets.lean) · [Cube](../companions/one-face/formal/Cube.lean) · [CubeResponse](../companions/one-face/formal/CubeResponse.lean) · [Leaf](../companions/one-face/formal/Leaf.lean)

## Introductory examples

[`companions/applied`](../companions/applied) · [`check.sh`](../companions/applied/check.sh) · [transcript](../companions/applied/verification.txt)

[BellBench](../companions/applied/BellBench.lean) · [MeshBench](../companions/applied/MeshBench.lean) · [Starts](../companions/applied/Starts.lean)


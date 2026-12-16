# NULLSPACE

The mathematics of seeing inside matter. Five papers on inverse problems, fundamental limits of observability, and breaking electrical indistinguishability with acoustic waves.

**203 pages · 87 core Lean modules · 3D physics simulations · STEP / GDSII**

[01 Grid precision](papers/Grid-Precision.pdf) · [02 Two currents](papers/Two-Currents.pdf) · [03 Finite pads](papers/Finite-Pad-Tomography.pdf) · [04 Coded monitors](papers/Coded-Monitors.pdf) · [05 Through the stack](papers/Through-the-Stack.pdf)

**Two-page briefs** · [Series guide](papers/Nullspace-Brief.pdf) · [Electrode findings](papers/Electrode-Findings.pdf)  
[All Lean sources](docs/LEAN.md) · [Bench drawings](papers/Coupon-Spec.pdf) · [Download v1.0.0](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/tag/v1.0.0) · [Individual kits](docs/REPRODUCE.md#download-a-single-kit)

Two battery stacks have the same thickness and the same electrical response at every frequency. Inside, a defect has moved by **225.8 µm**. Which measurement can tell them apart?

> [!IMPORTANT]
> **AI-assisted research drafts.** Lean checks selected mathematical implications. The analytical proofs, numerical enclosures and physical assumptions require independent review. All experiments are synthetic. No instrument was built, no clinical or hardware data were collected, and no priority claim is made. [Scope and original disclosures](docs/SCOPE.md)

## Five ways to ask what the boundary can see

| Paper · PDF | Result and its limits | Lean |
| --- | --- | ---: |
| **01** [Resistor grids](papers/Grid-Precision.pdf) · 52 pp | The closest full openings separate at order $n^{-3}$ with full boundary access. With $d_k$ the gap scale between probe sites, sparse pairs face $d_k^{-5}$ and $d_k^{-6}$ ceilings for openings and unknown losses. One scalar transfer has $T_1=\exp(-\Theta(n^2))$ for unknown severity. Six drives use a decaying (evanescent) mode to cancel independent fixed contact resistances. | [44](kits/01-grid/formal) |
| **02** [Two currents](papers/Two-Currents.pdf) · 91 pp | In the 3D complete electrode model (CEM), with known sites and sufficiently small pads, two currents yield a sharp local count of $5K+4$ for $K$ separated balls with unknown static contacts, including shunts. The draft derives a dilute crowding factor $\eta^{2K-1}$ and adaptive drift bounds $\beta \to \beta^2 \to h\beta^2$ under successive protocol assumptions. | [14](docs/LEAN.md#two-currents) |
| **03** [Finite pads](papers/Finite-Pad-Tomography.pdf) · 20 pp | A short disk theorem bounds complex passive CEM transfers. A Banach argument certifies exact noiseless collisions in a 1,222-variable finite head model. On a designed four-layer stack, four top-side drives resolve a single severe fault at 50 dB. Median filtering and verdict time was 0.23–0.26 ms. | [7](kits/03-pads/formal) |
| **04** [Depth limits and coded monitors](papers/Coded-Monitors.pdf) · 22 pp | For the matched-resistance prism, end data lose depth contrast as $e^{-2\pi d}$. A Sandia-scale tungsten TSV model still admits a sufficient 40 dB screen for severe area loss. The paper also studies a porous battery laminate and supplies industrial drawings. | [11](kits/04-monitors/formal) |
| **05** [Through the stack](papers/Through-the-Stack.pdf) · 18 pp | Swapping leaves preserves the shared-tab response. Masks 11 and 13 reach a common 350 kHz reflection record near 122 dB. A 12 kHz face-velocity ratio separates them under the stated 40 dB budget. A modal test uses pressure continuity to localize a single release plane without prescribing its shape. | [11](kits/05-stack/formal) |

## Try the hardest pair

![Two four-leaf stacks with films at 1, 2, 4 and 1, 3, 4. Their signed velocity intervals at 12 kHz are separated by 0.062.](docs/swap.svg)

Both specimens are **998.2 µm** thick. The outer films shield a third film from both sides. Hold the two reflection readings and thickness fixed. Change only the real part of the ratio of the two mean face velocities.

```sh
python3 -B scripts/swap.py
```

| Velocity ratio | Decoder response |
| --- | --- |
| Withheld | Ambiguous between masks 11 and 13 |
| −1.806607 | Gaps in leaves 1, 2, 4 |
| −0.924802 | Gaps in leaves 1, 3, 4 |
| −1.330000 | Outside both allowed bands |

The demo uses synthetic inputs and the Python standard library. The separation assumes specified gas films, two accessible faces, bounded rear loading and qualified readouts. The 40 dB figure refers to normalized data. Raw electronics can require more precision. See [Paper 5](papers/Through-the-Stack.pdf), pages 8–9 and 14–17.

## Reproduce or challenge a result

Run `python3 -B scripts/restore.py` once after cloning for the two large files. It decompresses the rack STEP and joins the three parts of the numerical certificate, checking each SHA-256. The PDFs, Lean builds and demo work directly from a fresh clone.

- [01 · Grid experiments and proof map](kits/01-grid/README.md) · [02 · CEM certificates and synthetic tests](kits/02-currents/README.md)
- [03 · Finite head collisions and stack decoder](kits/03-pads/README.md) · [04 · Depth limits and array tests](kits/04-monitors/README.md) · [05 · Acoustic solver and interval checks](kits/05-stack/README.md)
- [8 × 8 rack STEP](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/rack_8x8.step) · [Wafer witness GDSII](kits/04-monitors/layout/witness.gds) · [CAD dimensions and assumptions](kits/04-monitors/layout/README.md) · [Acoustic specimen plan](kits/05-stack/hardware/Traveler.md)
- [Lean index and rebuild commands](docs/LEAN.md) · [Archive integrity](docs/REPRODUCE.md) · [ZIP checksums](docs/release-sha256.txt)

## Companion work

[One-face networks](papers/One-Face.pdf) and [finite-electrode asymptotics](papers/Finite-Electrodes.pdf) share a [companion kit](companions/one-face/README.md). The earlier [applied problems guide](papers/Applied-Problems.pdf) has [three introductory Lean examples](companions/applied/README.md). These are outside the five-paper totals.

The repository contains **96 Lean files** in total. The 87 main proof modules are accompanied by five one-face modules, three introductory files and one executable reader.

[MIT](LICENSE) for code and Lean · [CC BY 4.0](LICENSES/CC-BY-4.0.txt) for papers, figures, original data and drawings · [Attribution](docs/SCOPE.md#reuse)

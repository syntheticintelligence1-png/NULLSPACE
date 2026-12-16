# Reproduce the archive

The main paper PDFs total 52 + 91 + 20 + 22 + 18 = **203 pages**. The two briefs, companion PDFs, bench extract and individual plots are extra. [Start with the two-page guide](../papers/Nullspace-Brief.pdf).

The top-level [papers directory](../papers) carries the standalone editions. The seven project folders preserve the unpacked kit bytes, including their original manuscript copies and manifests. Some standalone PDF metadata differs from the kit copy. Use the PDF beside its TeX source for a per-kit checksum comparison.

## A quick test

Run from the repository root using Python 3.10 or later with assertions enabled.

```sh
python3 -B scripts/restore.py
python3 -B scripts/check.py
```

This verifies the original SHA-256 manifests, additional distribution hashes, guide links, 96 distinct Lean files and the four outcomes of the signed-velocity example. It calls the actual Paper 5 Python decoder. It does not invoke Lean or solve the underlying physics.

## A deeper check

[Formal builds](LEAN.md) use independent Lean projects. For simulations, work in clean copies, ideally a separate Python environment per study. Regenerating results can change logs and hashes. Follow each kit's instructions and pin the specified package versions.

| Target | Entry point |
| --- | --- |
| Grid precision and sparse layouts | [Proof map and experiments](../kits/01-grid/README.md) |
| Two currents | [Synthetic comparisons](../kits/02-currents/lab2/README.md) and [finite certificate](../kits/02-currents/certcheck/README.md) |
| Finite pads | [Run the archived head and stack comparison](../kits/03-pads/README.md) |
| Coded monitors | [Counterexamples and fixture checks](../kits/04-monitors/README.md) |
| Through the stack | [Fast and full volume checks](../kits/05-stack/README.md) |
| Companion work | [Cube and continuum](../companions/one-face/README.md) and [introductory examples](../companions/applied/README.md) |

## Download a single kit

[Release v1.0.0](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/tag/v1.0.0) contains the seven original ZIPs, their [SHA-256 checksums](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/SHA256SUMS.txt) and two individual downloads for the [rack assembly](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/rack_8x8.step) and [numerical certificate](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/dyadic.npz). The ZIPs are excluded from Git history.

To reproduce all seven locally, run the following from the repository root with a new output directory. The [builder](../scripts/rebuild_release.py) requires a byte-for-byte SHA-256 match before installing any output.

```sh
python3 -B scripts/restore.py
python3 -B scripts/rebuild_release.py ../NULLSPACE-assets
```

The source files include a losslessly compressed STEP assembly and a split numerical certificate. The [restore script](../scripts/restore.py) checks both against their original digests. The individual ZIPs contain the complete, restored files. Compare individual downloads with [release-sha256.txt](release-sha256.txt). The automatic GitHub source downloads cover the entire repository and have different digests.

| Asset | Corresponding source tree |
| --- | --- |
| [Grid-Proofs.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/Grid-Proofs.zip) | [01-grid](../kits/01-grid) · [Standalone grid paper](../papers/Grid-Precision.pdf) |
| [Two-Currents-Kit.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/Two-Currents-Kit.zip) | [02-currents](../kits/02-currents) |
| [Finite-Pad-Kit.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/Finite-Pad-Kit.zip) | [03-pads](../kits/03-pads) |
| [Coded-Monitors-Kit.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/Coded-Monitors-Kit.zip) | [04-monitors](../kits/04-monitors) |
| [Through-the-Stack-Kit.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/Through-the-Stack-Kit.zip) | [05-stack](../kits/05-stack) |
| [One-Face-Kit.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/One-Face-Kit.zip) | [one-face](../companions/one-face) |
| [Applied-Lean-Kit.zip](https://github.com/syntheticintelligence1-png/NULLSPACE/releases/download/v1.0.0/Applied-Lean-Kit.zip) | [applied](../companions/applied) |

The [series guide source](../scripts/reader.py) uses ReportLab and the DejaVu font family. The README diagram is an editable SVG. The original kits include their own plotting code or figures where available.

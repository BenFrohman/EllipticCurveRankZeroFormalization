# EllipticCurveRankZeroFormalization

[![Kernel certificate](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/lean-header.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

**Status: work in progress. Rank 0 is not proved here yet.** Lean 4 work toward rank 0 for $E : y^2 = x^3 + x^2 - 12$ by elementary Kummer maps (square classes of $x-2$ and $X$), constructive preimages and a naive height descent.

Five `sorry` remain: four in `PhiHom.lean` (the `AddMonoidHom` case split: duplication and generic cases) and one in `DualComposition.lean`. The Kernel certificate CI therefore stays red until they are proved; nothing is skipped or hidden. Remaining assembly: glue the Vieta collinearity lemmas, the preimage theorems and the height comparison into one master theorem.

Modules (all built by `lake build`): `EllipticCurveRankZeroFormalization.lean`, `CompleteDescent.lean`, `DualComposition.lean`, `LatestFormalization.lean`, `MasterFormalization.lean`, `PhiHom.lean`. Build notes: [BUILD.md](BUILD.md).

No Zenodo record is linked to this repository yet.

## How to reproduce

One command, from a clone (needs [elan](https://github.com/leanprover/elan); it installs `leanprover/lean4:v4.14.0` from `lean-toolchain`):

```bash
lake exe cache get && lake build
```

The dependency lock file is `lake-manifest.json`. It was produced by Lake itself in the **Lake manifest** CI workflow, not written by hand.

## What CI checks

- **Kernel certificate** (`.github/workflows/kernel-certificate.yml`): installs the pinned toolchain with elan, records the toolchain and the sha256 of `lake-manifest.json`, runs `lake build`, scans every tracked `.lean` file and the full build log for `sorry`/`admit`/`native_decide`/`axiom` (no skip lists), runs `#print axioms` (`collectAxioms`) on every theorem, and replays every module through Lean's external kernel checker. The raw logs are uploaded as the `kernel-certificate` artifact of each run. Only that official CI artifact counts as a certificate.
- **Lean header** (`.github/workflows/lean-header.yml`): every Lean file starts with the copyright block (`scripts/lean_header.py --check .`).
- **Lake manifest** (`.github/workflows/lake-manifest.yml`): regenerates the lock file with `lake update` when the lakefile or toolchain changes.

Accepted axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

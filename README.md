# EllipticCurveRankZeroFormalization

[![Kernel certificate](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurveRankZeroFormalization/actions/workflows/lean-header.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

**Status (branch `feat/rank0-real-proof-20261201`, local build only; no official CI run yet).** For $E : y^2 = x^3 + x^2 - 12$ over $\mathbb{Q}$ the library proves, with no hypotheses, that $E(\mathbb{Q}) = \{O, (2,0)\}$, $\#E(\mathbb{Q}) = 2$ and `Module.rank ℤ E(ℚ) = 0` (`MasterFormalization.rank_zero_and_rational_points`), and that the 2-isogenous curve $E' : y^2 = x^3 - 14x^2 - 15x$ has $E'(\mathbb{Q}) = \{O, (0,0), (-1,0), (15,0)\}$ and rank 0. The proof is a complete descent via the 2-isogeny $E \to E'$ (`EllipticCurveRankZero/RationalPoints.lean`): the square classes of the first descent map are cut down by sign and a mod-3 obstruction, those of the dual map by 2-adic obstructions, and the surviving class gives an infinite descent on primitive solutions of $u^4 + 7u^2k^2 + 16k^4 = W^2$. Nothing about the Tate–Shafarevich group is defined or proved. The former placeholder `rank_zero_and_sha_trivial : True` has been removed.

Modules (all built by `lake build`): `EllipticCurveRankZero/RationalPoints.lean`, `EllipticCurveRankZero/MordellWeil.lean`, `EllipticCurveRankZero/Semantics.lean` (draft semantics lock, not yet approved), `MasterFormalization.lean`, `EllipticCurveRankZeroFormalization.lean`, `CompleteDescent.lean`, `DualComposition.lean`, `PhiHom.lean`, `LatestFormalization.lean`, `RankZeroDescent.lean`, `RankZeroDescentV1.lean`, `EllipticCurveRankZero/Bezout.lean`. Build notes: [BUILD.md](BUILD.md).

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

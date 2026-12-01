# Local build instructions

Prerequisite: [elan](https://github.com/leanprover/elan) (it installs `leanprover/lean4:v4.14.0` from `lean-toolchain`).

```bash
git clone https://github.com/BenFrohman/EllipticCurveRankZeroFormalization.git
cd EllipticCurveRankZeroFormalization
lake exe cache get   # prebuilt Mathlib v4.14.0, pinned in lake-manifest.json
lake build
```

Expected outcome: `lake build` succeeds for all 12 library modules with no `declaration uses 'sorry'`.
`#print axioms` on the locked theorems (`lake env lean scripts/TruthGateAxioms.lean`) reports only
`propext`, `Classical.choice`, `Quot.sound`.

Paper: `cd paper && latexmk -pdf frohman-ec-rank0.tex` (needs a TeX Live with `amsart`, `listings`,
and the `OT2` font encoding from `texlive-lang-cyrillic`).

Curve: `E : y² = x³ + x² − 12`, `Δ = −61440 = −2¹²·3·5`, conductor 240 (PARI/GP; not formalized).

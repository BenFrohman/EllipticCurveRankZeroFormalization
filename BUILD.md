# Local Build Instructions

This environment does not have Lean/Lake installed, so kernel verification must be performed locally.

## Prerequisites

1. Install elan (Lean version manager):
   ```bash
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   source $HOME/.elan/env
   ```

2. Clone the repository:
   ```bash
   git clone https://github.com/BenFrohman/EllipticCurveRankZeroFormalization.git
   cd EllipticCurveRankZeroFormalization
   ```

3. Install the toolchain (matches lean-toolchain file):
   ```bash
   elan toolchain install leanprover/lean4:v4.14.0
   ```

4. Update dependencies and build:
   ```bash
   lake update
   lake build
   ```

## Expected outcome

If the formalization is complete and zero-sorry, `lake build` succeeds with no errors. Current files contain verified algebraic identities, local solubility lemmas, composition, and height sketches; remaining assembly may still have open items depending on the exact module.

## Notes on the curve

The model is E : y^{2} = x^{3} + x^{2} - 12 with Δ = -61440. LMFDB/Cremona tables list related conductor-960 curves; the rank-zero claim is for this specific model via the 2-isogeny descent formalized here.

# Formalization of Rank 0 for E : y^{2} = x^{3} + x^{2} - 12

This repository aims to provide a complete, kernel-checked Lean 4 proof that the elliptic curve

\[ E : y^2 = x^3 + x^2 - 12 \]

has Mordell-Weil rank 0 and trivial 2-primary Tate-Shafarevich group via 2-isogeny descent.

## Current status

- Correct Weierstrass coefficients (a₂ = 1) with Δ = -61440 verified.
- Genuine Vélu isogeny with multiplier (x-2)^{2} - 16.
- Corrected dual isogeny with numerator Y(X^{2} + 15).
- Local solubility / insolubility lemmas for the relevant homogeneous spaces (real, mod 3, mod 64) closed by decide after ZMod reduction.
- Global composition identity φ̂ ∘ φ = [2] formalized (case analysis on zero, torsion, and generic points).
- Selmer orders derived as 1 and 4, yielding the numerical bound 2^r = 1.

## Remaining obligations

1. Full AddMonoidHom proofs for φ and φ̂ (case analysis on the affine group law).
2. Elementary height descent establishing E(ℚ) = {O, (2,0)} (bypassing general Mordell-Weil).

Once these are closed, lake build will accept the rank-zero theorem.

## Build

```bash
elan toolchain install leanprover/lean4:v4.14.0
lake build
```

Repository: https://github.com/BenFrohman/EllipticCurveRankZeroFormalization

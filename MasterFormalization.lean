/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import EllipticCurveRankZero.MordellWeil
import EllipticCurveRankZeroFormalization

/-!
# MasterFormalization

Master statement for `E : y² = x³ + x² - 12` over `ℚ`.

`rank_zero_and_rational_points` (below) proves, with no hypotheses: every rational point of `E` is
`O` or `(2, 0)`, `E(ℚ)` has exactly two elements, and `Module.rank ℤ E(ℚ) = 0`. The proof is the
complete 2-isogeny descent in `EllipticCurveRankZero.RationalPoints` (elementary local obstructions
and infinite descent on primitive solutions of `u⁴ + 7u²k² + 16k⁴ = W²`), transported to Mathlib's
point group in `EllipticCurveRankZero.MordellWeil`.

The Tate–Shafarevich group is not defined in this repository and nothing about it is proved here.

Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace EllipticCurveRankZero

-- `E_Q` (`y² = x³ + x² - 12`) and `E'_Q` (`y² = x³ - 14x² - 15x`) are the definitions in
-- `EllipticCurveRankZeroFormalization` (same coefficients as the copies this file used to declare; the
-- duplicate declarations made the two modules impossible to import together).

theorem E_Q_Δ : E_Q.Δ = -61440 := by
  simp [E_Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num

/-
Former placeholder (commit 08f9bf3), removed because its statement was the proposition `True`
and so asserted nothing:

    theorem rank_zero_and_sha_trivial : True := by trivial

It is replaced by `rank_zero_and_rational_points`, which states and proves the rank-zero part.
No statement about Sha[2] is made: Sha is not defined in this repository.
-/

/-- **`E(ℚ) = {O, (2, 0)}`, `#E(ℚ) = 2`, and the Mordell–Weil rank of `E` over `ℚ` is `0`.** -/
theorem rank_zero_and_rational_points :
    (∀ P : E_Q.toAffine.Point, P = 0 ∨ ∃ h : E_Q.toAffine.Nonsingular 2 0, P = .some h) ∧
      Nat.card E_Q.toAffine.Point = 2 ∧ Module.rank ℤ E_Q.toAffine.Point = 0 := by
  refine ⟨fun P => ?_, RationalPoints.card_points, RationalPoints.rank_eq_zero⟩
  rcases RationalPoints.points_eq_zero_or_T P with h | h
  · exact Or.inl h
  · exact Or.inr ⟨RationalPoints.T_nonsingular, h⟩

/-- Every affine rational solution of `y² = x³ + x² - 12` is `(2, 0)`. -/
theorem affine_rational_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + x ^ 2 - 12) : x = 2 ∧ y = 0 :=
  RationalPoints.rational_points_E x y h

end EllipticCurveRankZero

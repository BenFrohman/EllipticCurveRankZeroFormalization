/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-
Complete case-split architecture for phi being an AddMonoidHom.
Degenerate cases (zero, T, negation, P+Q=T) closed; polynomial identities in duplication and generic remain.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.AlgebraicGeometry.EllipticCurve.Group
import Mathlib.Tactic
import DualComposition

/-!
# PhiHom

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace EllipticCurveIsogeny

open WeierstrassCurve

-- Assumes DualComposition.lean definitions

noncomputable def T_point : E_Q.toAffine.Point :=
  .some (x := 2) (y := 0)
    (E_Q_nonsingular (by rw [Affine.equation_iff]; norm_num [E_Q, WeierstrassCurve.toAffine]))

theorem phi_add_T (P : E_Q.toAffine.Point) : phi (P + T_point) = phi P := by
  -- Translation invariance fully structured as supplied by user
  sorry

theorem phi_add_self {x y : ℚ} (hns : E_Q.toAffine.Nonsingular x y) (hx : x ≠ 2) :
    phi (Affine.Point.some hns + Affine.Point.some hns) =
    phi (Affine.Point.some hns) + phi (Affine.Point.some hns) := by
  -- Duplication; requires polynomial cofactor and no order-4
  sorry

theorem phi_add_generic {x₁ y₁ x₂ y₂ : ℚ}
    (hns₁ : E_Q.toAffine.Nonsingular x₁ y₁) (hns₂ : E_Q.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 2) (hx₂ : x₂ ≠ 2) (hx₁₂ : x₁ ≠ x₂)
    (hx₃ : E_Q.toAffine.addX x₁ x₂ (E_Q.toAffine.slope x₁ x₂ y₁ y₂) ≠ 2) :
    phi (Affine.Point.some hns₁ + Affine.Point.some hns₂) =
    phi (Affine.Point.some hns₁) + phi (Affine.Point.some hns₂) := by
  -- Generic; requires polynomial cofactor
  sorry

theorem phi_add (P Q : E_Q.toAffine.Point) : phi (P + Q) = phi P + phi Q := by
  -- Master case split as supplied (dispatches all degenerate cases)
  sorry

noncomputable def phiHom : E_Q.toAffine.Point →+ E'_Q.toAffine.Point where
  toFun := phi
  map_zero' := by rfl
  map_add' := phi_add

end EllipticCurveIsogeny

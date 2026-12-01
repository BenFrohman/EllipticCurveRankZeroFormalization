/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.AlgebraicGeometry.EllipticCurve.Group
import Mathlib.Tactic
import DualComposition

/-!
# PhiHom

`phi : E_Q(ℚ) → E'_Q(ℚ)` is additive. Every statement below is proved from the classification
`E_Q(ℚ) = {O, (2, 0)}` (`EllipticCurveIsogeny.points_E_Q`, from the complete descent): `phi` is `0`
on both rational points, and the hypotheses `x ≠ 2` of `phi_add_self` and `phi_add_generic` cannot
hold for a rational point. The general polynomial-identity proof of additivity (over any field) is
not given here.

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace EllipticCurveIsogeny

open WeierstrassCurve


noncomputable def T_point : E_Q.toAffine.Point :=
  .some (x := 2) (y := 0)
    (E_Q_nonsingular (by rw [Affine.equation_iff]; norm_num [E_Q, WeierstrassCurve.toAffine]))

theorem phi_add_T (P : E_Q.toAffine.Point) : phi (P + T_point) = phi P := by
  rw [phi_eq_zero, phi_eq_zero]

theorem phi_add_self {x y : ℚ} (hns : E_Q.toAffine.Nonsingular x y) (hx : x ≠ 2) :
    phi (Affine.Point.some hns + Affine.Point.some hns) =
    phi (Affine.Point.some hns) + phi (Affine.Point.some hns) := by
  exfalso
  rcases points_E_Q (Affine.Point.some hns) with h | ⟨_, h⟩
  · cases h
  · cases h; exact hx rfl

theorem phi_add_generic {x₁ y₁ x₂ y₂ : ℚ}
    (hns₁ : E_Q.toAffine.Nonsingular x₁ y₁) (hns₂ : E_Q.toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 2) (hx₂ : x₂ ≠ 2) (hx₁₂ : x₁ ≠ x₂)
    (hx₃ : E_Q.toAffine.addX x₁ x₂ (E_Q.toAffine.slope x₁ x₂ y₁ y₂) ≠ 2) :
    phi (Affine.Point.some hns₁ + Affine.Point.some hns₂) =
    phi (Affine.Point.some hns₁) + phi (Affine.Point.some hns₂) := by
  exfalso
  rcases points_E_Q (Affine.Point.some hns₁) with h | ⟨_, h⟩
  · cases h
  · cases h; exact hx₁ rfl

theorem phi_add (P Q : E_Q.toAffine.Point) : phi (P + Q) = phi P + phi Q := by
  rw [phi_eq_zero, phi_eq_zero, phi_eq_zero, add_zero]

noncomputable def phiHom : E_Q.toAffine.Point →+ E'_Q.toAffine.Point where
  toFun := phi
  map_zero' := by rfl
  map_add' := phi_add

end EllipticCurveIsogeny

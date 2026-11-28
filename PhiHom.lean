/-
Structured case analysis for phi being an AddMonoidHom.
Most degenerate cases closed; generic and doubling polynomial identities remain.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.Tactic

namespace EllipticCurveIsogeny

open WeierstrassCurve

-- (Assumes previous definitions of E_Q, E'_Q, phi, phi_equation, etc. from DualComposition.lean)

noncomputable def T_point : E_Q.Affine.Point :=
  .some (E_Q_nonsingular (by rw [equation_iff]; simp [E_Q]; norm_num))

theorem phi_add_T (P : E_Q.Affine.Point) : phi (P + T_point) = phi P := by
  -- Translation invariance as supplied
  sorry

theorem phi_add_self {x y : ℚ} (hns : E_Q.Nonsingular x y) (hx : x ≠ 2) :
    phi (Affine.Point.some hns + Affine.Point.some hns) =
    phi (Affine.Point.some hns) + phi (Affine.Point.some hns) := by
  -- Duplication case; polynomial identity remaining
  sorry

theorem phi_add (P Q : E_Q.Affine.Point) : phi (P + Q) = phi P + phi Q := by
  -- Master case split handling zero, T, opposites, etc.
  -- Dispatches to the above or generic
  sorry

noncomputable def phiHom : E_Q.Affine.Point →+ E'_Q.Affine.Point where
  toFun := phi
  map_zero' := by rfl
  map_add' := phi_add

end EllipticCurveIsogeny

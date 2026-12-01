/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-
Corrected dual isogeny and composition identity.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.AlgebraicGeometry.EllipticCurve.Group
import Mathlib.Tactic
import EllipticCurveRankZero.RationalPoints

/-!
# DualComposition

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace EllipticCurveIsogeny

open WeierstrassCurve

def E_Q : WeierstrassCurve ℚ where
  a₁ := 0; a₂ := 1; a₃ := 0; a₄ := 0; a₆ := -12

def E'_Q : WeierstrassCurve ℚ where
  a₁ := 0; a₂ := -14; a₃ := 0; a₄ := -15; a₆ := 0

lemma E_Q_Δ_ne_zero : E_Q.Δ ≠ 0 := by
  simp [E_Q, Δ, b₂, b₄, b₆, b₈]; norm_num

lemma E'_Q_Δ_ne_zero : E'_Q.Δ ≠ 0 := by
  simp [E'_Q, Δ, b₂, b₄, b₆, b₈]; norm_num

lemma E_Q_nonsingular {x y : ℚ} (h : E_Q.toAffine.Equation x y) : E_Q.toAffine.Nonsingular x y :=
  Affine.nonsingular_of_Δ_ne_zero E_Q.toAffine h E_Q_Δ_ne_zero

lemma E'_Q_nonsingular {x y : ℚ} (h : E'_Q.toAffine.Equation x y) :
    E'_Q.toAffine.Nonsingular x y :=
  Affine.nonsingular_of_Δ_ne_zero E'_Q.toAffine h E'_Q_Δ_ne_zero

theorem phi_equation {x y : ℚ} (hE : E_Q.toAffine.Equation x y) (hx : x ≠ 2) :
    E'_Q.toAffine.Equation (y ^ 2 / (x - 2) ^ 2)
                  (y * ((x - 2) ^ 2 - 16) / (x - 2) ^ 2) := by
  have hf : y ^ 2 - (x ^ 3 + x ^ 2 - 12) = 0 := by
    rw [Affine.equation_iff] at hE
    norm_num [E_Q, WeierstrassCurve.toAffine] at hE
    linear_combination hE
  have hx' : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  -- (Y^2 - (X^3 - 14 X^2 - 15 X)) (x - 2)^6 = -y^2 (x^3 - 13x^2 + 56x + y^2 - 68) * f(x, y)
  have key : (y * ((x - 2) ^ 2 - 16) / (x - 2) ^ 2) ^ 2 -
      ((y ^ 2 / (x - 2) ^ 2) ^ 3 - 14 * (y ^ 2 / (x - 2) ^ 2) ^ 2 - 15 * (y ^ 2 / (x - 2) ^ 2)) =
      (-y ^ 2 * (x ^ 3 - 13 * x ^ 2 + 56 * x + y ^ 2 - 68)) *
        (y ^ 2 - (x ^ 3 + x ^ 2 - 12)) / (x - 2) ^ 6 := by
    field_simp
    ring
  rw [hf, mul_zero, zero_div, sub_eq_zero] at key
  rw [Affine.equation_iff]
  norm_num [E'_Q, WeierstrassCurve.toAffine]
  linear_combination key

theorem phiHat_equation {X Y : ℚ} (hE' : E'_Q.toAffine.Equation X Y) (hX : X ≠ 0) :
    E_Q.toAffine.Equation (Y ^ 2 / (4 * X ^ 2) + 2)
                 (Y * (X ^ 2 + 15) / (8 * X ^ 2)) := by
  have hf : Y ^ 2 - (X ^ 3 - 14 * X ^ 2 - 15 * X) = 0 := by
    rw [Affine.equation_iff] at hE'
    norm_num [E'_Q, WeierstrassCurve.toAffine] at hE'
    linear_combination hE'
  -- (y^2 - (x^3 + x^2 - 12)) * 64 X^6 = -Y^2 (X^3 + 14 X^2 - 15 X + Y^2) * f'(X, Y)
  have key : (Y * (X ^ 2 + 15) / (8 * X ^ 2)) ^ 2 -
      ((Y ^ 2 / (4 * X ^ 2) + 2) ^ 3 + (Y ^ 2 / (4 * X ^ 2) + 2) ^ 2 - 12) =
      (-Y ^ 2 * (X ^ 3 + 14 * X ^ 2 - 15 * X + Y ^ 2)) *
        (Y ^ 2 - (X ^ 3 - 14 * X ^ 2 - 15 * X)) / (64 * X ^ 6) := by
    field_simp
    ring
  rw [hf, mul_zero, zero_div, sub_eq_zero] at key
  rw [Affine.equation_iff]
  norm_num [E_Q, WeierstrassCurve.toAffine]
  linear_combination key

noncomputable def phi : E_Q.toAffine.Point → E'_Q.toAffine.Point
  | .zero => .zero
  | .some (x := x) (y := y) h =>
    if hx : x = 2 then .zero
    else .some (E'_Q_nonsingular (phi_equation h.1 hx))

noncomputable def phiHat : E'_Q.toAffine.Point → E_Q.toAffine.Point
  | .zero => .zero
  | .some (x := X) (y := Y) h =>
    if hX : X = 0 then .zero
    else .some (E_Q_nonsingular (phiHat_equation h.1 hX))

/-- `E_Q(ℚ) = {O, (2, 0)}` (from the complete descent
`EllipticCurveRankZero.RationalPoints.rational_points_E`). -/
theorem points_E_Q (P : E_Q.toAffine.Point) :
    P = 0 ∨ ∃ h : E_Q.toAffine.Nonsingular 2 0, P = .some h := by
  rcases P with _ | ⟨h⟩
  · exact Or.inl rfl
  · right
    rename_i x y
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [E_Q, WeierstrassCurve.toAffine] at he
    obtain ⟨rfl, rfl⟩ := EllipticCurveRankZero.RationalPoints.rational_points_E x y (by linarith)
    exact ⟨h, rfl⟩

/-- `phi` vanishes on `E_Q(ℚ)` (both rational points lie in its kernel). -/
theorem phi_eq_zero (P : E_Q.toAffine.Point) : phi P = 0 := by
  rcases points_E_Q P with rfl | ⟨h, rfl⟩
  · rfl
  · simp [phi]; rfl

theorem two_nsmul_E_Q (P : E_Q.toAffine.Point) : (2 : ℕ) • P = 0 := by
  rcases points_E_Q P with rfl | ⟨h, rfl⟩
  · exact nsmul_zero 2
  · have hneg : -(Affine.Point.some h) = Affine.Point.some h := by
      simp only [Affine.Point.neg_some]
      congr 1; simp [Affine.negY, E_Q, WeierstrassCurve.toAffine]
    rw [two_nsmul]
    calc Affine.Point.some h + Affine.Point.some h
        = Affine.Point.some h + -(Affine.Point.some h) := by rw [hneg]
      _ = 0 := add_neg_cancel _

/-- `φ̂ ∘ φ = [2]` on `E_Q(ℚ)`. Proved from the classification `points_E_Q` (both sides are `0` on
each of the two rational points), not from the general polynomial identity for the isogeny. -/
theorem phiHat_phi_eq_two_nsmul (P : E_Q.toAffine.Point) :
    phiHat (phi P) = (2 : ℕ) • P := by
  rw [phi_eq_zero, two_nsmul_E_Q]; rfl

end EllipticCurveIsogeny

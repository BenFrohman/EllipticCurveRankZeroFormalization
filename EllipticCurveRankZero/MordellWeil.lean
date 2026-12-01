/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Group
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite
import EllipticCurveRankZero.RationalPoints

/-!
# EllipticCurveRankZero.MordellWeil

The Mordell–Weil group of `E : y² = x³ + x² - 12` over `ℚ`, as Mathlib's group
`E.toAffine.Point` of rational points (the point at infinity is `0`).

* `points_eq_zero_or_T` : every point is `0` or `T = (2, 0)`.
* `two_nsmul_eq_zero` : every point is 2-torsion.
* `card_points` : `Nat.card E(ℚ) = 2`, so `E(ℚ) ≅ ℤ/2ℤ`.
* `rank_eq_zero` : `Module.rank ℤ E(ℚ) = 0` (the Mordell–Weil rank is `0`), and
  `finrank_eq_zero`.
* The same for the 2-isogenous curve `E' : y² = x³ - 14x² - 15x`: `E'(ℚ) = {0, (0,0), (-1,0), (15,0)}`
  (`points_E'`), `rank_E'_eq_zero`.

Nothing here concerns the Tate–Shafarevich group; it is not defined or used.
-/

namespace EllipticCurveRankZero.RationalPoints

open WeierstrassCurve

/-- `E : y² = x³ + x² - 12` over `ℚ` (`a₁ = a₃ = a₄ = 0`, `a₂ = 1`, `a₆ = -12`). -/
def E : WeierstrassCurve ℚ where
  a₁ := 0; a₂ := 1; a₃ := 0; a₄ := 0; a₆ := -12

/-- `E' : y² = x³ - 14x² - 15x` over `ℚ`, 2-isogenous to `E`. -/
def E' : WeierstrassCurve ℚ where
  a₁ := 0; a₂ := -14; a₃ := 0; a₄ := -15; a₆ := 0

theorem E_Δ : E.Δ = -61440 := by
  simp [E, Δ, b₂, b₄, b₆, b₈]; norm_num

theorem E'_Δ : E'.Δ = 921600 := by
  simp [E', Δ, b₂, b₄, b₆, b₈]; norm_num

theorem E_equation_iff (x y : ℚ) : E.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x ^ 2 - 12 := by
  rw [Affine.equation_iff]
  simp only [E, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linarith

theorem E'_equation_iff (x y : ℚ) :
    E'.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 14 * x ^ 2 - 15 * x := by
  rw [Affine.equation_iff]
  simp only [E', WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linarith

theorem T_nonsingular : E.toAffine.Nonsingular 2 0 :=
  Affine.nonsingular_of_Δ_ne_zero _ ((E_equation_iff 2 0).mpr (by norm_num))
    (by rw [show E.toAffine = E from rfl, E_Δ]; norm_num)

/-- The rational 2-torsion point `T = (2, 0)`. -/
noncomputable def T : E.toAffine.Point := .some T_nonsingular

/-- **`E(ℚ) = {O, (2, 0)}`.** -/
theorem points_eq_zero_or_T (P : E.toAffine.Point) : P = 0 ∨ P = T := by
  rcases P with _ | ⟨h⟩
  · exact Or.inl rfl
  · right
    obtain ⟨hx, hy⟩ := rational_points_E _ _ ((E_equation_iff _ _).mp h.1)
    subst hx; subst hy; rfl

theorem T_ne_zero : T ≠ 0 := by
  intro h; cases h

theorem neg_T : -T = T := by
  simp only [T, Affine.Point.neg_some]
  congr 1; simp [Affine.negY, E, WeierstrassCurve.toAffine]

theorem T_add_T : T + T = 0 := by
  calc T + T = T + -T := by rw [neg_T]
    _ = 0 := add_neg_cancel T

theorem two_nsmul_eq_zero (P : E.toAffine.Point) : 2 • P = 0 := by
  rcases points_eq_zero_or_T P with rfl | rfl
  · exact nsmul_zero 2
  · rw [two_nsmul]; exact T_add_T

theorem card_points : Nat.card E.toAffine.Point = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨0, T, T_ne_zero.symm, ?_⟩
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact points_eq_zero_or_T P

/-- **The Mordell–Weil rank of `E` over `ℚ` is `0`**: `Module.rank ℤ E(ℚ) = 0`. -/
theorem rank_eq_zero : Module.rank ℤ E.toAffine.Point = 0 := by
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨2, two_ne_zero, ?_⟩
  rw [two_zsmul, ← two_nsmul]; exact two_nsmul_eq_zero P

theorem finrank_eq_zero : Module.finrank ℤ E.toAffine.Point = 0 :=
  Module.finrank_eq_zero_of_rank_eq_zero rank_eq_zero

/-- **`E'(ℚ) = {O, (0,0), (-1,0), (15,0)}`.** -/
theorem points_E' (P : E'.toAffine.Point) :
    P = 0 ∨ ∃ (x : ℚ) (h : E'.toAffine.Nonsingular x 0), (x = 0 ∨ x = -1 ∨ x = 15) ∧ P = .some h := by
  rcases P with _ | ⟨h⟩
  · exact Or.inl rfl
  · right
    rename_i x y
    obtain ⟨hy, hx⟩ := rational_points_E' _ _ ((E'_equation_iff _ _).mp h.1)
    subst hy
    exact ⟨x, h, hx, rfl⟩

theorem two_nsmul_eq_zero_E' (P : E'.toAffine.Point) : 2 • P = 0 := by
  rcases points_E' P with rfl | ⟨x, h, -, rfl⟩
  · exact nsmul_zero 2
  · have hneg : -(Affine.Point.some h) = Affine.Point.some h := by
      simp only [Affine.Point.neg_some]
      congr 1; simp [Affine.negY, E', WeierstrassCurve.toAffine]
    rw [two_nsmul]
    calc Affine.Point.some h + Affine.Point.some h
        = Affine.Point.some h + -(Affine.Point.some h) := by rw [hneg]
      _ = 0 := add_neg_cancel _

/-- The Mordell–Weil rank of the isogenous curve `E'` over `ℚ` is `0`. -/
theorem rank_E'_eq_zero : Module.rank ℤ E'.toAffine.Point = 0 := by
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨2, two_ne_zero, ?_⟩
  rw [two_zsmul, ← two_nsmul]; exact two_nsmul_eq_zero_E' P

end EllipticCurveRankZero.RationalPoints

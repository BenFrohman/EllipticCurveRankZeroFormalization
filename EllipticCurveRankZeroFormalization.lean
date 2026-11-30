/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

-- Skeleton with corrected models and closed modular lemmas.
-- Full AddMonoidHom and height descent remain to be completed.

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# EllipticCurveRankZeroFormalization

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace EllipticCurveRankZero

open WeierstrassCurve

def E_Q : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := 0
  a₆ := -12

def E'_Q : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -14
  a₃ := 0
  a₄ := -15
  a₆ := 0

theorem E_Q_discriminant : E_Q.Δ = -61440 := by
  simp [E_Q, Δ, b₂, b₄, b₆, b₈]; norm_num

theorem T_on_E_Q : E_Q.toAffine.Equation 2 0 := by
  rw [Affine.equation_iff]; norm_num [E_Q, WeierstrassCurve.toAffine]

-- Modular obstruction lemmas (closed)
lemma zmod3_obstruction :
    ∀ u v w : ZMod 3, u ≠ 0 ∨ v ≠ 0 →
      w ^ 2 ≠ 2 * u ^ 4 + 7 * u ^ 2 * v ^ 2 + 8 * v ^ 4 := by
  decide

lemma zmod64_obstruction :
    ∀ u v w : ZMod 64, (u.val % 2 ≠ 0 ∨ v.val % 2 ≠ 0) →
      w ^ 2 ≠ 3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4 := by
  -- `decide!` (Lean v4.14.0) evaluates the same `Decidable` instance in the kernel only.
  decide!

end EllipticCurveRankZero

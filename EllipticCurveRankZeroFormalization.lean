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

/-- The squares modulo 64 (kernel enumeration of the 64 residues). -/
theorem sq_mod64_mem : ∀ w : ZMod 64,
    w ^ 2 ∈ ({0, 1, 4, 9, 16, 17, 25, 33, 36, 41, 49, 57} : Finset (ZMod 64)) := by
  decide!

/-- `3u⁴ - 14u²v² - 5v⁴` is never a square modulo 64 when `u` or `v` is odd (kernel enumeration of
the `64 · 64` pairs). -/
theorem quartic_mod64_not_mem : ∀ u v : ZMod 64, (u.val % 2 ≠ 0 ∨ v.val % 2 ≠ 0) →
    3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4 ∉
      ({0, 1, 4, 9, 16, 17, 25, 33, 36, 41, 49, 57} : Finset (ZMod 64)) := by
  decide!

-- Same statement as before; the earlier single `decide!` over all `64³` triples ran out of memory,
-- so the proof now combines the two enumerations above (`64` and `64²` cases).
lemma zmod64_obstruction :
    ∀ u v w : ZMod 64, (u.val % 2 ≠ 0 ∨ v.val % 2 ≠ 0) →
      w ^ 2 ≠ 3 * u ^ 4 - 14 * u ^ 2 * v ^ 2 - 5 * v ^ 4 := by
  intro u v w h hw
  exact quartic_mod64_not_mem u v h (hw ▸ sq_mod64_mem w)

end EllipticCurveRankZero

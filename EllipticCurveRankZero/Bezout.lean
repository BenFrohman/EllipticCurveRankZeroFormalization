/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

-- Bezout identities for the duplication map on the shifted curve
import Mathlib.Tactic

/-!
# EllipticCurveRankZero.Bezout

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

def F_hom (p q : ℤ) : ℤ := (p ^ 2 - 16 * q ^ 2) ^ 2
def G_hom (p q : ℤ) : ℤ := 4 * p * q * (p ^ 2 + 7 * p * q + 16 * q ^ 2)

theorem bezout_q7 (p q : ℤ) :
    (12 * p ^ 2 * q + 56 * p * q ^ 2 + 60 * q ^ 3) * F_hom p q +
    (-3 * p ^ 3 + 7 * p ^ 2 * q + 80 * p * q ^ 2 - 224 * q ^ 3) * G_hom p q =
    15360 * q ^ 7 := by
  dsimp [F_hom, G_hom]; ring

theorem bezout_p7 (p q : ℤ) :
    (15 * p ^ 3 + 224 * p ^ 2 * q + 768 * p * q ^ 2) * F_hom p q +
    (-56 * p ^ 3 + 320 * p ^ 2 * q + 448 * p * q ^ 2 - 3072 * q ^ 3) * G_hom p q =
    15 * p ^ 7 := by
  dsimp [F_hom, G_hom]; ring

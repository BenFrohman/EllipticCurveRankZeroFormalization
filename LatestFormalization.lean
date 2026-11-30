/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

-- Latest user-supplied formalization skeleton (constructive preimages, local checks, height sketches).
-- Some modular decide claims and GCD bounds require local verification; see comments.
-- Full content is long; key pieces are in CompleteDescent.lean and DualComposition.lean.
-- Run `lake build` locally after cloning.

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

/-!
# LatestFormalization

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace Latest

def E : WeierstrassCurve ℚ where
  a₁ := 0; a₂ := 1; a₃ := 0; a₄ := 0; a₆ := -12

theorem E_discriminant : E.Δ = -61440 := by
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num

-- Additional theorems from user messages can be appended and checked via lake build.

end Latest

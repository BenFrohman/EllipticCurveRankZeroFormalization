/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurveRankZero.Semantics
import MasterFormalization

/-!
# Truth gate axiom check

Run by `.github/workflows/truth-gate.yml` with `lake env lean scripts/TruthGateAxioms.lean`; the
output is checked by `scripts/verify_lock.py --axioms`.
-/

#print axioms EllipticCurveRankZero.Semantics.intended_correspondence
#print axioms EllipticCurveRankZero.Semantics.formal_claim_holds
#print axioms EllipticCurveRankZero.Semantics.paper_claim_holds
#print axioms EllipticCurveRankZero.rank_zero_and_rational_points

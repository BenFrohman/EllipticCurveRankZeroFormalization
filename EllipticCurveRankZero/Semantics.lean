/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurveRankZero.MordellWeil

/-!
# EllipticCurveRankZero.Semantics

Semantics lock. It records what the Lean development proves (`formal_claim`), an independent Lean
transcription of the paper's main theorem (`paper_claim`), and a proof of
`formal_claim ↔ paper_claim` by real reasoning (not `Iff.rfl`).

Source of the English claim: `paper/main-theorem.tex` (Theorem 1.1 of the paper
`paper/frohman-ec-rank0.tex`, Section 1; DOI 10.5281/zenodo.24699236),
sha256 `9ebb17b12f6b23c4e82013ea6fbc1f9943eaa53ada521d01d4eda8a58b148bb1`, verbatim:

> Let $E/\mathbb{Q}$ be the elliptic curve $y^2 = x^3 + x^2 - 12$ and let $T = (2,0)$. Then $E(\mathbb{Q}) = \{\mathcal{O}, T\}$, and the Mordell--Weil rank of $E$ over $\mathbb{Q}$ is $0$.

`paper_claim` transcribes exactly this sentence: every point of Mathlib's group of rational points
of the Weierstrass curve `[a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, -12]` is `O` (`0`) or `(2, 0)`, and that
group has rank `0` as a `ℤ`-module. Nothing about the Tate–Shafarevich group is stated: it is not
defined in this repository, and the paper makes no claim about it.

Approval and hashes: `truth-gate.lock.json`; checked by `scripts/verify_lock.py` in the Truth gate
workflow.
-/

namespace EllipticCurveRankZero.Semantics

/-- What the development proves (`RationalPoints.rational_points_E`): every rational solution of
`y² = x³ + x² - 12` is `(2, 0)`. -/
def formal_claim : Prop :=
  ∀ x y : ℚ, y ^ 2 = x ^ 3 + x ^ 2 - 12 → x = 2 ∧ y = 0

/-- Independent transcription of Theorem 1.1 ("E(ℚ) = {O, T}, and the Mordell–Weil rank is 0") for
`E : y² = x³ + x² - 12`, `T = (2, 0)`, in Mathlib's language: every point of the group of rational
points of the Weierstrass curve `[a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, -12]` is `O` or `(2, 0)`, and
that group has rank `0` as a `ℤ`-module. Written from the quote; does not mention `formal_claim`. -/
def paper_claim : Prop :=
  (∀ P : (({ a₁ := 0, a₂ := 1, a₃ := 0, a₄ := 0, a₆ := -12 } : WeierstrassCurve ℚ).toAffine).Point,
      P = 0 ∨ ∃ h : (({ a₁ := 0, a₂ := 1, a₃ := 0, a₄ := 0, a₆ := -12 } :
        WeierstrassCurve ℚ).toAffine).Nonsingular 2 0, P = .some h) ∧
    Module.rank ℤ (({ a₁ := 0, a₂ := 1, a₃ := 0, a₄ := 0, a₆ := -12 } :
      WeierstrassCurve ℚ).toAffine).Point = 0

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro hf
    refine ⟨fun P => ?_, ?_⟩
    · rcases P with _ | ⟨h⟩
      · exact Or.inl rfl
      · right
        rename_i x y
        have he := h.1
        rw [WeierstrassCurve.Affine.equation_iff] at he
        simp only [WeierstrassCurve.toAffine] at he
        obtain ⟨rfl, rfl⟩ := hf x y (by linarith)
        exact ⟨h, rfl⟩
    · -- every point is `O` or `T`, and `T + T = 0`, so every point is torsion
      rw [rank_eq_zero_iff]
      intro P
      refine ⟨2, two_ne_zero, ?_⟩
      rw [two_zsmul]
      rcases P with _ | ⟨h⟩
      · rfl
      · rename_i x y
        have he := h.1
        rw [WeierstrassCurve.Affine.equation_iff] at he
        simp only [WeierstrassCurve.toAffine] at he
        obtain ⟨rfl, rfl⟩ := hf x y (by linarith)
        have hneg : -(WeierstrassCurve.Affine.Point.some h) = WeierstrassCurve.Affine.Point.some h := by
          simp only [WeierstrassCurve.Affine.Point.neg_some]
          congr 1; simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine]
        calc WeierstrassCurve.Affine.Point.some h + WeierstrassCurve.Affine.Point.some h
            = WeierstrassCurve.Affine.Point.some h + -(WeierstrassCurve.Affine.Point.some h) := by
              rw [hneg]
          _ = 0 := add_neg_cancel _
  · rintro ⟨hP, -⟩ x y hxy
    have heq : (({ a₁ := 0, a₂ := 1, a₃ := 0, a₄ := 0, a₆ := -12 } :
        WeierstrassCurve ℚ).toAffine).Equation x y := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.toAffine]
      linarith
    have hns := WeierstrassCurve.Affine.nonsingular_of_Δ_ne_zero _ heq (by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, WeierstrassCurve.toAffine]
      norm_num)
    rcases hP (.some hns) with h | ⟨_, h⟩
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

theorem formal_claim_holds : formal_claim := RationalPoints.rational_points_E

/-- The transcribed claim, obtained through the correspondence. -/
theorem paper_claim_holds : paper_claim := intended_correspondence.mp formal_claim_holds

end EllipticCurveRankZero.Semantics

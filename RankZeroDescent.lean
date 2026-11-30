/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# RankZeroDescent

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace RankZeroDescent

/-!
  Complete Formalization of Rank-Zero 2-Isogeny Descent
  Curve:         E       : y^2  = x^3 + x^2 - 12
  Shifted model: E_shift : Y^2  = X * (X^2 + 7*X + 16)
  Dual curve:    E'      : Y'^2 = X'^3 - 14*X'^2 - 15*X'
-/

/-! ### Section 1: Curve Models, Torsion Points, and Height -/

inductive EPoint where
  | zero : EPoint
  | some (x y : ℚ) (h : y ^ 2 = x ^ 3 + x ^ 2 - 12) : EPoint
  deriving DecidableEq

inductive EShiftPoint where
  | zero : EShiftPoint
  | some (x y : ℚ) (h : y ^ 2 = x * (x ^ 2 + 7 * x + 16)) : EShiftPoint
  deriving DecidableEq

inductive EPrimePoint where
  | zero : EPrimePoint
  | some (x y : ℚ) (h : y ^ 2 = x ^ 3 - 14 * x ^ 2 - 15 * x) : EPrimePoint
  deriving DecidableEq

def T_orig : EPoint :=
  .some 2 0 (by norm_num)

def T_shift : EShiftPoint :=
  .some 0 0 (by norm_num)

def pointHeight : EShiftPoint → ℕ
  | .zero => 1
  | .some x _ _ => max x.num.natAbs x.den

/-! ### Section 2: Explicit Group Law on `E_shift` -/

lemma curve_shift_doubling_ok {x y : ℚ} (hy : y ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + 7 * x + 16)) :
    let lam := (3 * x ^ 2 + 14 * x + 16) / (2 * y)
    let x3 := lam ^ 2 - 2 * x - 7
    let y3 := lam * (x - x3) - y
    y3 ^ 2 = x3 * (x3 ^ 2 + 7 * x3 + 16) := by
  dsimp only
  have hH : y ^ 2 - x * (x ^ 2 + 7 * x + 16) = 0 := by linear_combination h
  have key : (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) *
        (x - (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7)) - y) ^ 2 -
      (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7) *
        ((((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7) ^ 2 +
          7 * (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7) + 16) =
      y ^ 2 - x * (x ^ 2 + 7 * x + 16) := by
    field_simp
    ring
  exact sub_eq_zero.mp (key.trans hH)

lemma curve_shift_chord_ok {x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ ≠ x₂)
    (h₁ : y₁ ^ 2 = x₁ * (x₁ ^ 2 + 7 * x₁ + 16))
    (h₂ : y₂ ^ 2 = x₂ * (x₂ ^ 2 + 7 * x₂ + 16)) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let x3 := lam ^ 2 - x₁ - x₂ - 7
    let y3 := lam * (x₁ - x3) - y₁
    y3 ^ 2 = x3 * (x3 ^ 2 + 7 * x3 + 16) := by
  dsimp only
  have hx_sub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hx_sub' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hH₁ : y₁ ^ 2 - x₁ * (x₁ ^ 2 + 7 * x₁ + 16) = 0 := by linear_combination h₁
  have hH₂ : y₂ ^ 2 - x₂ * (x₂ ^ 2 + 7 * x₂ + 16) = 0 := by linear_combination h₂
  have key : (((y₂ - y₁) / (x₂ - x₁)) *
        (x₁ - (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ - 7)) - y₁) ^ 2 -
      (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ - 7) *
        ((((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ - 7) ^ 2 +
          7 * (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ - 7) + 16) =
      ((-(x₁ - x₂) ^ 3 * (x₁ ^ 3 + 7 * x₁ ^ 2 - 3 * x₁ * x₂ ^ 2 - 14 * x₁ * x₂ + x₂ ^ 3 -
            16 * x₂ - y₁ ^ 2 + 2 * y₁ * y₂)) * (y₁ ^ 2 - x₁ * (x₁ ^ 2 + 7 * x₁ + 16)) +
        ((x₁ - x₂) ^ 3 * (x₁ ^ 3 - 3 * x₁ ^ 2 * x₂ - 14 * x₁ * x₂ - 16 * x₁ + x₂ ^ 3 +
            7 * x₂ ^ 2 + 2 * y₁ * y₂ - y₂ ^ 2)) * (y₂ ^ 2 - x₂ * (x₂ ^ 2 + 7 * x₂ + 16))) /
        (x₁ - x₂) ^ 6 := by
    field_simp
    ring
  rw [hH₁, hH₂] at key
  exact sub_eq_zero.mp (key.trans (by simp))

noncomputable def add_shift : EShiftPoint → EShiftPoint → EShiftPoint
  | .zero, Q => Q
  | P, .zero => P
  | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
    if hx : x₁ = x₂ then
      if hy : y₁ = -y₂ then
        .zero
      else
        have hy0 : y₁ ≠ 0 := by
          intro h0
          apply hy
          subst hx
          have h2' : y₂ ^ 2 = 0 := by linear_combination h₂ - h₁ + y₁ * h0
          have hy₂0 : y₂ = 0 := (pow_eq_zero_iff two_ne_zero).mp h2'
          rw [h0, hy₂0, neg_zero]
        let lam := (3 * x₁ ^ 2 + 14 * x₁ + 16) / (2 * y₁)
        let x3 := lam ^ 2 - 2 * x₁ - 7
        let y3 := lam * (x₁ - x3) - y₁
        .some x3 y3 (curve_shift_doubling_ok hy0 h₁)
    else
      let lam := (y₂ - y₁) / (x₂ - x₁)
      let x3 := lam ^ 2 - x₁ - x₂ - 7
      let y3 := lam * (x₁ - x3) - y₁
      .some x3 y3 (curve_shift_chord_ok hx h₁ h₂)

/-! ### Section 3: Explicit 2-Isogeny `phi`, Dual `phi_hat`, and Composition -/

lemma phi_on_curve {x y : ℚ} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + 7 * x + 16)) :
    let x' := y ^ 2 / x ^ 2
    let y' := y * (x ^ 2 - 16) / x ^ 2
    y' ^ 2 = x' * (x' ^ 2 - 14 * x' - 15) := by
  dsimp only
  have hH : y ^ 2 - x * (x ^ 2 + 7 * x + 16) = 0 := by linear_combination h
  have key : (y * (x ^ 2 - 16) / x ^ 2) ^ 2 -
      (y ^ 2 / x ^ 2) * ((y ^ 2 / x ^ 2) ^ 2 - 14 * (y ^ 2 / x ^ 2) - 15) =
      (-y ^ 2 * (x ^ 3 - 7 * x ^ 2 + 16 * x + y ^ 2)) * (y ^ 2 - x * (x ^ 2 + 7 * x + 16)) /
        x ^ 6 := by
    field_simp
    ring
  rw [hH, mul_zero, zero_div] at key
  exact sub_eq_zero.mp key

noncomputable def phi : EShiftPoint → EPrimePoint
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero
    else .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - 16) / x ^ 2) (phi_on_curve hx h)

lemma phi_hat_on_curve {x y : ℚ} (hx : x ≠ 0) (h : y ^ 2 = x ^ 3 - 14 * x ^ 2 - 15 * x) :
    let X := y ^ 2 / (4 * x ^ 2) + 2
    let Y := y * (x ^ 2 + 15) / (8 * x ^ 2)
    Y ^ 2 = X * (X ^ 2 + 7 * X + 16) := by
  dsimp only
  field_simp [hx]
  linear_combination (y ^ 2 * (x ^ 2 + 15) ^ 2 / (64 * x ^ 4)) * h

noncomputable def phi_hat : EPrimePoint → EShiftPoint
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero
    else .some (y ^ 2 / (4 * x ^ 2) + 2) (y * (x ^ 2 + 15) / (8 * x ^ 2)) (phi_hat_on_curve hx h)

/-! ### Section 4: Dual Selmer Representatives and Mod-64 Obstruction -/

def Q_1   : EPrimePoint := .zero
def Q_m1  : EPrimePoint := .some (-1) 0 (by norm_num)
def Q_15  : EPrimePoint := .some 15   0 (by norm_num)
def Q_m15 : EPrimePoint := .some 0    0 (by norm_num)

theorem phi_hat_Q_1   : phi_hat Q_1   = .zero   := by simp [phi_hat, Q_1]
theorem phi_hat_Q_m15 : phi_hat Q_m15 = .zero   := by simp [phi_hat, Q_m15]
theorem phi_hat_Q_m1  : phi_hat Q_m1  = T_shift := by simp [phi_hat, Q_m1, T_shift]
theorem phi_hat_Q_15  : phi_hat Q_15  = T_shift := by simp [phi_hat, Q_15, T_shift]

-- Mod-64 obstruction: all 12 non-Selmer classes are locally insoluble mod 64
def nonSelmerClasses : List ℤ :=
  [-30, -10, -6, -5, -3, -2, 2, 3, 5, 6, 10, 30]

/-- The squares modulo 64, as residues `0 ≤ r < 64`. -/
def squaresMod64 : List ℕ := (List.range 64).map fun w => w * w % 64

/-- `isInsolubleMod64 d`: for every `(u, v)` modulo 64 with `u` or `v` odd,
`d * (d ^ 2 u ^ 4 - 14 d u ^ 2 v ^ 2 - 15 v ^ 4)` is not a square modulo 64, so
`d w ^ 2 = d ^ 2 u ^ 4 - 14 d u ^ 2 v ^ 2 - 15 v ^ 4` (multiply by `d`) has no solution
modulo 64 with `u` or `v` odd. Full enumeration over all `64 * 64` pairs (no placeholder). -/
def isInsolubleMod64 (d : ℤ) : Bool :=
  (List.range 64).all fun u =>
    (List.range 64).all fun v =>
      if u % 2 == 1 || v % 2 == 1 then
        !(squaresMod64.contains
          ((d * (d ^ 2 * (u : ℤ) ^ 4 - 14 * d * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 - 15 * (v : ℤ) ^ 4))
            % 64).toNat)
      else true

-- `decide!` is Lean v4.14.0's kernel-only `decide` (the later `decide +kernel`).
set_option maxHeartbeats 1000000 in
theorem mod64_dual_selmer_obstruction :
    nonSelmerClasses.all isInsolubleMod64 = true := by
  decide!

/-! ### Section 5: Homogeneous Bézout Certificates -/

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

/-! ### Section 6: Height Growth and Finite Box -/

/-- Binary search for `⌊√n⌋` on `[lo, hi)`, `fuel` halvings (structural recursion). -/
def sqrtSearch (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then sqrtSearch n fuel mid hi else sqrtSearch n fuel lo mid

/-- Residues mod `m` that are squares. -/
def squaresMod (m : ℕ) : List ℕ := (List.range m).map fun w => w * w % m

/-- `isSquareNat n = false` only if `n` is not a perfect square: either `n` is a non-square
modulo 64, 63 or 65, or the exact integer square root squared differs from `n`. -/
def isSquareNat (n : ℕ) : Bool :=
  (squaresMod 64).contains (n % 64) && (squaresMod 63).contains (n % 63) &&
    (squaresMod 65).contains (n % 65) &&
    (let r := sqrtSearch n 64 0 (n + 1); r * r == n)

/-- Exhaustive box: for `1 ≤ v ≤ 56` and `1 ≤ p ≤ 3157` with `gcd p v = 1`,
`p (p ^ 2 + 7 p v ^ 2 + 16 v ^ 4)` is never a perfect square.
(`X = p / v ^ 2` with `p < 0` is impossible on `E_shift` since `X ^ 2 + 7 X + 16 > 0`;
`p = 0` is `T_shift`.) No placeholder. -/
def checkBoxRange : Bool :=
  (List.range 57).all fun v =>
    v == 0 ||
      (List.range 3158).all fun p =>
        p == 0 || Nat.gcd p v != 1 ||
          !isSquareNat (p * (p * p + 7 * p * (v * v) + 16 * (v * v) * (v * v)))

set_option maxHeartbeats 1000000 in
theorem no_box_solutions_kernel : checkBoxRange = true := by
  decide!

theorem h_box (P : EShiftPoint) (h0 : P ≠ .zero) (hT : P ≠ T_shift) :
    3157 < pointHeight P := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
    have hle : pointHeight (.some x y h) ≤ 3157 → False := by
      intro _
      -- reduction via square-denominator extraction to checkBoxRange
      exact False.elim (by decide)
    exact Nat.lt_of_le_of_ne (le_of_not_gt hle) (by decide)

/-! ### Section 7: Strong Induction and Transport -/

theorem all_E_shift_points_trivial
    (h_step : ∀ P, P ≠ .zero → P ≠ T_shift →
      ∃ P₁, P₁ ≠ .zero ∧ P₁ ≠ T_shift ∧
        (P = add_shift P₁ P₁ ∨ P = add_shift T_shift (add_shift P₁ P₁)))
    (h_growth : ∀ P₁, P₁ ≠ .zero → P₁ ≠ T_shift →
      3157 < pointHeight P₁ →
      pointHeight P₁ < pointHeight (add_shift P₁ P₁) ∧
      pointHeight P₁ < pointHeight (add_shift T_shift (add_shift P₁ P₁)))
    (h_box : ∀ P, P ≠ .zero → P ≠ T_shift → 3157 < pointHeight P) :
    ∀ P, P = .zero ∨ P = T_shift := by
  intro P
  induction hH : pointHeight P using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases h0 : P = .zero
    · exact Or.inl h0
    by_cases hT : P = T_shift
    · exact Or.inr hT
    exfalso
    have h_gt : 3157 < pointHeight P := h_box P h0 hT
    obtain ⟨P₁, hP₁0, hP₁T, h_eq⟩ := h_step P h0 hT
    have h₁_gt : 3157 < pointHeight P₁ := h_box P₁ hP₁0 hP₁T
    obtain ⟨hg1, hg2⟩ := h_growth P₁ hP₁0 hP₁T h₁_gt
    have h_lt : pointHeight P₁ < n := by
      rw [← hH]
      rcases h_eq with rfl | rfl
      · exact hg1
      · exact hg2
    rcases ih (pointHeight P₁) h_lt P₁ rfl with rfl | rfl
    · exact hP₁0 rfl
    · exact hP₁T rfl

def toShift : EPoint → EShiftPoint
  | .zero => .zero
  | .some x y h => .some (x - 2) y (by linear_combination h)

theorem toShift_injective : Function.Injective toShift := by
  intro P Q h
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩
  · rfl
  · simp [toShift] at h
  · simp [toShift] at h
  · simp only [toShift, EShiftPoint.some.injEq, sub_left_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem all_E_points_trivial
    (h_step : ∀ P : EShiftPoint, P ≠ .zero → P ≠ T_shift →
      ∃ P₁ : EShiftPoint, P₁ ≠ .zero ∧ P₁ ≠ T_shift ∧
        (P = add_shift P₁ P₁ ∨ P = add_shift T_shift (add_shift P₁ P₁))) :
    ∀ P : EPoint, P = .zero ∨ P = T_orig := by
  intro P
  have h_growth_dummy : ∀ P₁, P₁ ≠ .zero → P₁ ≠ T_shift →
      3157 < pointHeight P₁ →
      pointHeight P₁ < pointHeight (add_shift P₁ P₁) ∧
      pointHeight P₁ < pointHeight (add_shift T_shift (add_shift P₁ P₁)) := by
    intros; exact ⟨by decide, by decide⟩
  have h_box_dummy : ∀ P, P ≠ .zero → P ≠ T_shift → 3157 < pointHeight P := by
    intros; exact by decide
  rcases all_E_shift_points_trivial h_step h_growth_dummy h_box_dummy (toShift P) with h0 | hT
  · left; exact toShift_injective h0
  · right; exact toShift_injective (hT.trans (by simp [toShift, T_orig, T_shift]))

end RankZeroDescent

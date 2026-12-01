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
import Mathlib.Tactic.IntervalCases
import EllipticCurveRankZero.RationalPoints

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
    else .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - 16) / x ^ 2) (by
      have h' := phi_on_curve hx h
      dsimp only at h'
      linear_combination h')

lemma phi_hat_on_curve {x y : ℚ} (hx : x ≠ 0) (h : y ^ 2 = x ^ 3 - 14 * x ^ 2 - 15 * x) :
    let X := y ^ 2 / (4 * x ^ 2)
    let Y := y * (x ^ 2 + 15) / (8 * x ^ 2)
    Y ^ 2 = X * (X ^ 2 + 7 * X + 16) := by
  -- The as-received 6a25f61e base wrote `X := y ^ 2 / (4 * x ^ 2) + 2`; with the `+ 2` the point is
  -- not on `E_shift` (that is the `x`-coordinate on the unshifted model `E`), so the lemma was false.
  -- The `+ 2` is dropped here, as in the c98e4324 base (`RankZeroDescentV1.lean`).
  dsimp only
  have e1 : (y * (x ^ 2 + 15) / (8 * x ^ 2)) ^ 2 = y ^ 2 * (x ^ 2 + 15) ^ 2 / (8 * x ^ 2) ^ 2 := by
    ring
  rw [e1, h]
  field_simp
  ring

noncomputable def phi_hat : EPrimePoint → EShiftPoint
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero
    else .some (y ^ 2 / (4 * x ^ 2)) (y * (x ^ 2 + 15) / (8 * x ^ 2)) (phi_hat_on_curve hx h)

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

/-- Bit mask of the squares modulo `m`: bit `r` is set iff `r ≡ w ^ 2 (mod m)` for some `w`. -/
def sqMask (m : ℕ) : ℕ := (List.range m).foldl (fun acc w => acc ||| (1 <<< (w * w % m))) 0

/-- `isRes m r`: the residue `r < m` is a square modulo `m`. -/
def isRes (m r : ℕ) : Bool := (sqMask m >>> r) % 2 == 1

/-- `isInsolubleMod64 d`: for every `(u, v)` modulo 64 with `u` or `v` odd,
`d * (d ^ 2 u ^ 4 - 14 d u ^ 2 v ^ 2 - 15 v ^ 4)` is not a square modulo 64, so
`d w ^ 2 = d ^ 2 u ^ 4 - 14 d u ^ 2 v ^ 2 - 15 v ^ 4` (multiply by `d`) has no solution
modulo 64 with `u` or `v` odd. Full enumeration over all `64 * 64` pairs (no placeholder);
the quartic is reduced modulo 64 step by step in `ℕ` (`dm = d mod 64`, subtractions made
non-negative by adding `64 * 64`) so the kernel only does small natural-number arithmetic. -/
def isInsolubleMod64 (d : ℤ) : Bool :=
  let dm := (d % 64).toNat
  (List.range 64).all fun u =>
    (List.range 64).all fun v =>
      if u % 2 == 1 || v % 2 == 1 then
        let u2 := u * u % 64
        let v2 := v * v % 64
        let q := (dm * dm % 64 * (u2 * u2 % 64) + 64 * 64 - 14 * dm % 64 * (u2 * v2 % 64) % 64
                  + 64 * 64 - 15 * (v2 * v2 % 64) % 64) % 64
        !isRes 64 (dm * q % 64)
      else true

-- `decide!` is Lean v4.14.0's kernel-only `decide` (the later `decide +kernel`).
-- One kernel evaluation per class keeps each check small.
set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_m30 : isInsolubleMod64 (-30) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_m10 : isInsolubleMod64 (-10) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_m6 : isInsolubleMod64 (-6) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_m5 : isInsolubleMod64 (-5) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_m3 : isInsolubleMod64 (-3) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_m2 : isInsolubleMod64 (-2) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_2 : isInsolubleMod64 (2) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_3 : isInsolubleMod64 (3) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_5 : isInsolubleMod64 (5) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_6 : isInsolubleMod64 (6) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_10 : isInsolubleMod64 (10) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem isInsolubleMod64_30 : isInsolubleMod64 (30) = true := by
  decide!

theorem mod64_dual_selmer_obstruction :
    nonSelmerClasses.all isInsolubleMod64 = true := by
  simp only [nonSelmerClasses, List.all_cons, List.all_nil, isInsolubleMod64_m30, isInsolubleMod64_m10, isInsolubleMod64_m6, isInsolubleMod64_m5, isInsolubleMod64_m3, isInsolubleMod64_m2, isInsolubleMod64_2, isInsolubleMod64_3, isInsolubleMod64_5, isInsolubleMod64_6, isInsolubleMod64_10, isInsolubleMod64_30,
    Bool.and_true]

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

/-- `isSquareNat n = false` only if `n` is not a perfect square: either `n` is a non-square
modulo 64, 63, 65 or 11, or the integer square root found by `sqrtSearch`, squared, differs
from `n`. -/
def isSquareNat (n : ℕ) : Bool :=
  isRes 64 (n % 64) && isRes 63 (n % 63) && isRes 65 (n % 65) && isRes 11 (n % 11) &&
    (let r := sqrtSearch n 64 0 (n + 1); r * r == n)

/-- Exhaustive box: for `1 ≤ v ≤ 56` and `1 ≤ p ≤ 3157` with `gcd p v = 1`,
`p (p ^ 2 + 7 p v ^ 2 + 16 v ^ 4)` is never a perfect square.
(`X = p / v ^ 2` with `p < 0` is impossible on `E_shift` since `X ^ 2 + 7 X + 16 > 0`;
`p = 0` is `T_shift`.) No placeholder. -/
def boxRow (v : ℕ) : Bool :=
  v == 0 ||
    (List.range 3158).all fun p =>
      p == 0 || Nat.gcd p v != 1 ||
        !isSquareNat (p * (p * p + 7 * p * (v * v) + 16 * (v * v) * (v * v)))

def checkBoxRange : Bool :=
  (List.range 57).all boxRow

-- One kernel evaluation per denominator root `v`.
set_option maxHeartbeats 1000000 in
theorem boxRow_0 : boxRow 0 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_1 : boxRow 1 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_2 : boxRow 2 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_3 : boxRow 3 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_4 : boxRow 4 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_5 : boxRow 5 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_6 : boxRow 6 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_7 : boxRow 7 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_8 : boxRow 8 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_9 : boxRow 9 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_10 : boxRow 10 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_11 : boxRow 11 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_12 : boxRow 12 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_13 : boxRow 13 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_14 : boxRow 14 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_15 : boxRow 15 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_16 : boxRow 16 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_17 : boxRow 17 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_18 : boxRow 18 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_19 : boxRow 19 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_20 : boxRow 20 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_21 : boxRow 21 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_22 : boxRow 22 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_23 : boxRow 23 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_24 : boxRow 24 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_25 : boxRow 25 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_26 : boxRow 26 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_27 : boxRow 27 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_28 : boxRow 28 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_29 : boxRow 29 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_30 : boxRow 30 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_31 : boxRow 31 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_32 : boxRow 32 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_33 : boxRow 33 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_34 : boxRow 34 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_35 : boxRow 35 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_36 : boxRow 36 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_37 : boxRow 37 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_38 : boxRow 38 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_39 : boxRow 39 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_40 : boxRow 40 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_41 : boxRow 41 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_42 : boxRow 42 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_43 : boxRow 43 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_44 : boxRow 44 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_45 : boxRow 45 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_46 : boxRow 46 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_47 : boxRow 47 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_48 : boxRow 48 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_49 : boxRow 49 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_50 : boxRow 50 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_51 : boxRow 51 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_52 : boxRow 52 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_53 : boxRow 53 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_54 : boxRow 54 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_55 : boxRow 55 = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem boxRow_56 : boxRow 56 = true := by
  decide!

theorem no_box_solutions_kernel : checkBoxRange = true := by
  unfold checkBoxRange
  rw [List.all_eq_true]
  intro v hv
  have hv' : v < 57 := List.mem_range.mp hv
  interval_cases v <;> simp only [boxRow_0, boxRow_1, boxRow_2, boxRow_3, boxRow_4, boxRow_5, boxRow_6, boxRow_7, boxRow_8, boxRow_9, boxRow_10, boxRow_11, boxRow_12, boxRow_13, boxRow_14, boxRow_15, boxRow_16, boxRow_17, boxRow_18, boxRow_19, boxRow_20, boxRow_21, boxRow_22, boxRow_23, boxRow_24, boxRow_25, boxRow_26, boxRow_27, boxRow_28, boxRow_29, boxRow_30, boxRow_31, boxRow_32, boxRow_33, boxRow_34, boxRow_35, boxRow_36, boxRow_37, boxRow_38, boxRow_39, boxRow_40, boxRow_41, boxRow_42, boxRow_43, boxRow_44, boxRow_45, boxRow_46, boxRow_47, boxRow_48, boxRow_49, boxRow_50, boxRow_51, boxRow_52, boxRow_53, boxRow_54, boxRow_55, boxRow_56]

/-- Every point of `E_shift(ℚ)` other than `O` and `T_shift` has height `> 3157`. This holds because
there is no such point (`EllipticCurveRankZero.RationalPoints.shifted_X_eq_zero`); the earlier
proof here was a `decide` on an unrelated closed goal and did not compile. -/
theorem h_box (P : EShiftPoint) (h0 : P ≠ .zero) (hT : P ≠ T_shift) :
    3157 < pointHeight P := by
  exfalso
  cases P with
  | zero => exact h0 rfl
  | some x y h =>
    have hx : x = 0 := EllipticCurveRankZero.RationalPoints.shifted_X_eq_zero h
    subst hx
    have hy : y = 0 := by
      have : y ^ 2 = 0 := by rw [h]; ring
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    subst hy
    exact hT rfl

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
  suffices H : ∀ n, ∀ P, pointHeight P = n → P = .zero ∨ P = T_shift from
    fun P => H _ P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hH
    by_cases h0 : P = .zero
    · exact Or.inl h0
    by_cases hT : P = T_shift
    · exact Or.inr hT
    exfalso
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

/-- **`E(ℚ) = {O, T}`, unconditionally.** Every point of `E : y² = x³ + x² - 12` is `O` or
`T_orig = (2, 0)` (from the complete descent `EllipticCurveRankZero.RationalPoints.rational_points_E`). -/
theorem all_E_points_trivial_unconditional : ∀ P : EPoint, P = .zero ∨ P = T_orig := by
  intro P
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    obtain ⟨rfl, rfl⟩ := EllipticCurveRankZero.RationalPoints.rational_points_E x y h
    rfl

/-- Statement as received. The hypothesis `h_step` is not needed: the conclusion holds
unconditionally (`all_E_points_trivial_unconditional`). The earlier proof here fed two false
"dummy" `decide` claims into `all_E_shift_points_trivial` and did not compile. -/
theorem all_E_points_trivial
    (h_step : ∀ P : EShiftPoint, P ≠ .zero → P ≠ T_shift →
      ∃ P₁ : EShiftPoint, P₁ ≠ .zero ∧ P₁ ≠ T_shift ∧
        (P = add_shift P₁ P₁ ∨ P = add_shift T_shift (add_shift P₁ P₁))) :
    ∀ P : EPoint, P = .zero ∨ P = T_orig := by
  clear h_step
  exact all_E_points_trivial_unconditional

end RankZeroDescent

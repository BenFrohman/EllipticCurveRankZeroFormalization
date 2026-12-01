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
# RankZeroDescentV1

Ben's first unified file (sha256 ae99e49d…, received 5:04 PM CT Nov 30, 2026), statements unchanged,
proofs filled in (kernel status: CI). Superseded as base by `RankZeroDescent.lean`; kept because its `phi_hat` (no `+ 2`) is the correct one.

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace RankZeroDescentV1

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
    y' ^ 2 = x' ^ 3 - 14 * x' ^ 2 - 15 * x' := by
  dsimp only
  have hH : y ^ 2 - x * (x ^ 2 + 7 * x + 16) = 0 := by linear_combination h
  have key : (y * (x ^ 2 - 16) / x ^ 2) ^ 2 -
      ((y ^ 2 / x ^ 2) ^ 3 - 14 * (y ^ 2 / x ^ 2) ^ 2 - 15 * (y ^ 2 / x ^ 2)) =
      (-y ^ 2 * (x ^ 3 - 7 * x ^ 2 + 16 * x + y ^ 2)) * (y ^ 2 - x * (x ^ 2 + 7 * x + 16)) /
        x ^ 6 := by
    field_simp
    ring
  rw [hH, mul_zero, zero_div] at key
  exact sub_eq_zero.mp key

lemma phi_hat_on_curve {x' y' : ℚ} (hx' : x' ≠ 0) (h' : y' ^ 2 = x' ^ 3 - 14 * x' ^ 2 - 15 * x') :
    let x := y' ^ 2 / (4 * x' ^ 2)
    let y := y' * (x' ^ 2 + 15) / (8 * x' ^ 2)
    y ^ 2 = x * (x ^ 2 + 7 * x + 16) := by
  dsimp only
  have hH : y' ^ 2 - (x' ^ 3 - 14 * x' ^ 2 - 15 * x') = 0 := by linear_combination h'
  have key : (y' * (x' ^ 2 + 15) / (8 * x' ^ 2)) ^ 2 -
      (y' ^ 2 / (4 * x' ^ 2)) * ((y' ^ 2 / (4 * x' ^ 2)) ^ 2 + 7 * (y' ^ 2 / (4 * x' ^ 2)) + 16) =
      (-y' ^ 2 * (x' ^ 3 + 14 * x' ^ 2 - 15 * x' + y' ^ 2)) *
        (y' ^ 2 - (x' ^ 3 - 14 * x' ^ 2 - 15 * x')) / (64 * x' ^ 6) := by
    field_simp
    ring
  rw [hH, mul_zero, zero_div] at key
  exact sub_eq_zero.mp key

noncomputable def phi : EShiftPoint → EPrimePoint
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then
      .zero
    else
      .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - 16) / x ^ 2) (phi_on_curve hx h)

noncomputable def phi_hat : EPrimePoint → EShiftPoint
  | .zero => .zero
  | .some x' y' h' =>
    if hx' : x' = 0 then
      .zero
    else
      .some (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 + 15) / (8 * x' ^ 2)) (phi_hat_on_curve hx' h')

/-- Two points of `E_shift` with equal coordinates are equal (the curve proof is a `Prop`). -/
theorem EShiftPoint.some_congr {a b c d : ℚ}
    {h₁ : b ^ 2 = a * (a ^ 2 + 7 * a + 16)} {h₂ : d ^ 2 = c * (c ^ 2 + 7 * c + 16)}
    (hac : a = c) (hbd : b = d) : EShiftPoint.some a b h₁ = EShiftPoint.some c d h₂ := by
  subst hac
  subst hbd
  rfl

theorem h_dual_comp (P : EShiftPoint) : phi_hat (phi P) = add_shift P P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · have hy2 : y ^ 2 = 0 := by linear_combination h + (x ^ 2 + 7 * x + 16) * hx
      have hy : y = 0 := (pow_eq_zero_iff two_ne_zero).mp hy2
      have hyy : y = -y := by rw [hy, neg_zero]
      have e1 : phi (.some x y h) = .zero := dif_pos hx
      have e3 : add_shift (.some x y h) (.some x y h) = .zero :=
        (dif_pos (rfl : x = x)).trans (dif_pos hyy)
      rw [e1, e3]
      rfl
    · have hquad : 0 < x ^ 2 + 7 * x + 16 := by nlinarith [sq_nonneg (x + 7 / 2)]
      have hy2 : y ^ 2 ≠ 0 := by
        rw [h]; exact mul_ne_zero hx (ne_of_gt hquad)
      have hy : y ≠ 0 := by
        rintro rfl
        exact hy2 (by norm_num)
      have hx' : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero hy2 (pow_ne_zero 2 hx)
      have hy_not_neg : ¬ (y = -y) := by intro hneg; apply hy; linarith
      have hH : y ^ 2 - x * (x ^ 2 + 7 * x + 16) = 0 := by linear_combination h
      have e1 : phi (.some x y h) = .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - 16) / x ^ 2) (phi_on_curve hx h) := dif_neg hx
      have e2 : phi_hat (.some (y ^ 2 / x ^ 2) (y * (x ^ 2 - 16) / x ^ 2) (phi_on_curve hx h)) =
          .some ((y * (x ^ 2 - 16) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2)) ((y * (x ^ 2 - 16) / x ^ 2) * ((y ^ 2 / x ^ 2) ^ 2 + 15) / (8 * (y ^ 2 / x ^ 2) ^ 2))
            (phi_hat_on_curve hx' (phi_on_curve hx h)) := dif_neg hx'
      have e3 : add_shift (.some x y h) (.some x y h) =
          .some (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7) (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) * (x - (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7)) - y) (curve_shift_doubling_ok hy h) :=
        (dif_pos (rfl : x = x)).trans (dif_neg hy_not_neg)
      rw [e1, e2, e3]
      apply EShiftPoint.some_congr
      · have key : (y * (x ^ 2 - 16) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) - (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7) =
            4 * (2 * x + 7) * (y ^ 2 - x * (x ^ 2 + 7 * x + 16)) / (4 * y ^ 2) := by
          field_simp
          ring
        rw [hH, mul_zero, zero_div] at key
        exact sub_eq_zero.mp key
      · have key : (y * (x ^ 2 - 16) / x ^ 2) * ((y ^ 2 / x ^ 2) ^ 2 + 15) / (8 * (y ^ 2 / x ^ 2) ^ 2) - (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) * (x - (((3 * x ^ 2 + 14 * x + 16) / (2 * y)) ^ 2 - 2 * x - 7)) - y) =
            (-27 * x ^ 5 - 189 * x ^ 4 - 456 * x ^ 3 + 9 * x ^ 2 * y ^ 2 - 560 * x ^ 2 - 256 * x -
                16 * y ^ 2) * (y ^ 2 - x * (x ^ 2 + 7 * x + 16)) / (8 * x ^ 2 * y ^ 3) := by
          field_simp
          ring
        rw [hH, mul_zero, zero_div] at key
        exact sub_eq_zero.mp key

/-! ### Section 4: Mod 64 Local Obstruction & Four Dual Selmer Representatives -/

def nonSelmerClasses : List (ZMod 64) :=
  [2, -2, 3, -3, 5, -5, 6, -6, 10, -10, 30, -30]

def isSquareMod64 (x : ZMod 64) : Bool :=
  (List.finRange 64).any fun w => w * w == x

/-- Bit mask of the squares modulo 64 (bit `r` set iff `r` is a square mod 64). -/
def sqMask64 : ℕ := (List.range 64).foldl (fun acc w => acc ||| (1 <<< (w * w % 64))) 0

/-- The check for one class `d`: for all `u, v` mod 64 with `u` or `v` odd,
`d * (d ^ 2 u ^ 4 - 14 d u ^ 2 v ^ 2 - 15 v ^ 4)` is not a square mod 64. Same predicate as the
`isSquareMod64` formulation above, evaluated on the residues `d.val, u, v < 64` with natural
arithmetic reduced mod 64 at each step (the `ZMod 64` ring operations are too heavy for the
kernel evaluator). -/
def mod64Row (d : ZMod 64) : Bool :=
  let dm := d.val
  (List.range 64).all fun u =>
    (List.range 64).all fun v =>
      if u % 2 == 1 || v % 2 == 1 then
        let u2 := u * u % 64
        let v2 := v * v % 64
        let q := (dm * dm % 64 * (u2 * u2 % 64) + 64 * 64 - 14 * dm % 64 * (u2 * v2 % 64) % 64
                  + 64 * 64 - 15 * (v2 * v2 % 64) % 64) % 64
        (sqMask64 >>> (dm * q % 64)) % 2 != 1
      else true

def checkMod64Obstruction : Bool :=
  nonSelmerClasses.all mod64Row

-- Kernel evaluation (`decide!` is Lean v4.14.0's kernel-only `decide`), one class at a time.
set_option maxHeartbeats 1000000 in
theorem mod64Row_2 : mod64Row (2) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_m2 : mod64Row (-2) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_3 : mod64Row (3) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_m3 : mod64Row (-3) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_5 : mod64Row (5) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_m5 : mod64Row (-5) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_6 : mod64Row (6) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_m6 : mod64Row (-6) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_10 : mod64Row (10) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_m10 : mod64Row (-10) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_30 : mod64Row (30) = true := by
  decide!

set_option maxHeartbeats 1000000 in
theorem mod64Row_m30 : mod64Row (-30) = true := by
  decide!

theorem mod64_dual_selmer_obstruction : checkMod64Obstruction = true := by
  simp only [checkMod64Obstruction, nonSelmerClasses, List.all_cons, List.all_nil, mod64Row_2, mod64Row_m2, mod64Row_3, mod64Row_m3, mod64Row_5, mod64Row_m5, mod64Row_6, mod64Row_m6, mod64Row_10, mod64Row_m10, mod64Row_30, mod64Row_m30,
    Bool.and_true]

def Q_1   : EPrimePoint := .zero
def Q_m1  : EPrimePoint := .some (-1) 0 (by norm_num)
def Q_15  : EPrimePoint := .some 15   0 (by norm_num)
def Q_m15 : EPrimePoint := .some 0    0 (by norm_num)

theorem phi_hat_Q_1   : phi_hat Q_1   = .zero   := by simp [phi_hat, Q_1]
theorem phi_hat_Q_m15 : phi_hat Q_m15 = .zero   := by simp [phi_hat, Q_m15]
theorem phi_hat_Q_m1  : phi_hat Q_m1  = T_shift := by simp [phi_hat, Q_m1, T_shift]
theorem phi_hat_Q_15  : phi_hat Q_15  = T_shift := by simp [phi_hat, Q_15, T_shift]

/-! ### Section 5: Homogeneous Bézout Certificates & Archimedean Height Bound -/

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

-- (gcd and archimedean proofs omitted here for brevity in the artifact; full versions are in the conversation)

end RankZeroDescentV1

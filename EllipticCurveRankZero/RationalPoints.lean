/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# EllipticCurveRankZero.RationalPoints

The rational points of `E : y² = x³ + x² - 12` (conductor 240, `Δ = -61440`), by a complete
elementary descent via the 2-isogeny `E → E'`, `E' : y² = x³ - 14x² - 15x`.

Main results (no hypotheses beyond the curve equation):

* `rational_points_E` : every `(x, y) ∈ ℚ²` with `y² = x³ + x² - 12` is `(2, 0)`.
* `rational_points_E'` : every `(x, y) ∈ ℚ²` with `y² = x³ - 14x² - 15x` has `y = 0` and
  `x ∈ {0, -1, 15}`.

Proof outline. Shift `X = x - 2`, so `Y² = X(X² + 7X + 16)`.

1. `shifted_X_eq_zero` / `classify`: a point with `X ≠ 0` has `X = u²/k²` in lowest terms with
   `u⁴ + 7u²k² + 16k⁴ = W²` (the other square classes `-1, ±2` of the first descent map are
   excluded: negative classes by sign, class `2` by `no_class_two`, an obstruction mod 3).
2. `step_split`: for `k` odd, `(2W - S)(2W + S) = 15k⁴` with `S = 2u² + 7k²` and coprime factors,
   so `b s⁴ = a r⁴ + 14r²s² + 4u²` with `ab = 15`, `rs = k` (a point of a 2-covering of `E'`).
3. Classes `b = 3, 5` are 2-adically impossible (`no_b3`, `no_b5`); class `b = 1` is impossible
   (`no_b1`, via a further factorization and `no_class_two` / positivity); class `b = 15` gives a
   new primitive solution with a strictly smaller odd denominator (`case_b15`).
4. `no_solution_odd`: strong induction on the odd denominator (infinite descent).

All finite checks are `decide` over `ZMod 3`, `ZMod 8`, `ZMod 16`; there is no `native_decide`,
no `sorry`, and no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace EllipticCurveRankZero.RationalPoints


theorem sq_of_coprime_mul {a b c : ℕ} (h : Nat.Coprime a b) (hc : a * b = c ^ 2) :
    ∃ m, a = m ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hc

theorem pow4_of_coprime_mul {a b c : ℕ} (h : Nat.Coprime a b) (hc : a * b = c ^ 4) :
    ∃ m, a = m ^ 4 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hc

theorem sq_of_coprime3 {a b c d : ℕ} (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) (h : a * b * c = d ^ 2) :
    (∃ m, a = m ^ 2) ∧ (∃ n, b = n ^ 2) ∧ (∃ w, c = w ^ 2) := by
  have h1 : a * (b * c) = d ^ 2 := by rw [← h]; ring
  obtain ⟨m, hm⟩ := sq_of_coprime_mul (Nat.Coprime.mul_right hab hac) h1
  have h2 : (b * c) * a = d ^ 2 := by rw [← h]; ring
  obtain ⟨e, he⟩ := sq_of_coprime_mul (Nat.Coprime.mul hab.symm hac.symm) h2
  obtain ⟨n, hn⟩ := sq_of_coprime_mul hbc he
  have h3 : c * b = e ^ 2 := by rw [← he]; ring
  obtain ⟨w, hw⟩ := sq_of_coprime_mul hbc.symm h3
  exact ⟨⟨m, hm⟩, ⟨n, hn⟩, ⟨w, hw⟩⟩

theorem sq_cancel {c n X : ℕ} (hn : 0 < n) (h : c ^ 2 = n ^ 2 * X) :
    ∃ c', c = n * c' ∧ c' ^ 2 = X := by
  have hd : n ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨X, h⟩
  obtain ⟨c', rfl⟩ := hd
  refine ⟨c', rfl, ?_⟩
  have : n ^ 2 * c' ^ 2 = n ^ 2 * X := by rw [← h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem mod3_table : ∀ a b c : ZMod 3, 2 * a ^ 4 + 7 * a ^ 2 * b ^ 2 + 8 * b ^ 4 = c ^ 2 →
    a = 0 ∧ b = 0 := by decide

/-- The quartic `2m⁴ + 7m²n² + 8n⁴ = w²` has no solution with `gcd(m, n) = 1` (mod 3). -/
theorem no_class_two {m n w : ℕ} (hmn : Nat.Coprime m n)
    (h : 2 * m ^ 4 + 7 * m ^ 2 * n ^ 2 + 8 * n ^ 4 = w ^ 2) : False := by
  have h3 := congrArg (Nat.cast : ℕ → ZMod 3) h
  push_cast at h3
  obtain ⟨hm, hn⟩ := mod3_table _ _ _ h3
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at hm hn
  have := Nat.dvd_gcd hm hn
  rw [hmn] at this
  norm_num at this

/-- `s² + 2m⁴ + 8n⁴ = 7m²n²` forces `n = 0` (the form `2m⁴ - 7m²n² + 8n⁴` is positive definite). -/
theorem no_neg_class {m n s : ℕ} (hn : 0 < n) (h : s ^ 2 + 2 * m ^ 4 + 8 * n ^ 4 = 7 * m ^ 2 * n ^ 2) :
    False := by
  have h' : (8 : ℤ) * s ^ 2 + (4 * m ^ 2 - 7 * n ^ 2) ^ 2 + 15 * n ^ 4 = 0 := by
    have := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at this
    linear_combination 8 * this
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith [sq_nonneg (s : ℤ), sq_nonneg ((4 : ℤ) * m ^ 2 - 7 * n ^ 2), pow_pos hn' 4]

theorem odd_sq_eq (s : ℕ) (hs : s % 2 = 1) : ∃ σ : ℕ, s ^ 2 = 8 * σ + 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, s = 2 * i + 1 := ⟨s / 2, by omega⟩
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self i
  exact ⟨j, by nlinarith [hj]⟩

theorem sq_mod16 : ∀ x : ZMod 16, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 ∨ x ^ 2 = 9 := by decide
theorem sq_mod8 : ∀ x : ZMod 8, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide

/-- Class `b = 3` of the dual descent: `3s⁴ = 5r⁴ + 14r²s² + 4u²` has no solution with `r, s` odd
(2-adic obstruction: it forces `u² ≡ 12 (mod 16)`). -/
theorem no_b3 {r s u : ℕ} (hr : r % 2 = 1) (hs : s % 2 = 1)
    (h : 3 * s ^ 4 = 5 * r ^ 4 + 14 * r ^ 2 * s ^ 2 + 4 * u ^ 2) : False := by
  obtain ⟨σ, hσ⟩ := odd_sq_eq s hs
  obtain ⟨ρ, hρ⟩ := odd_sq_eq r hr
  have h' : (u : ℤ) ^ 2 = 16 * (3 * σ ^ 2 - 5 * ρ ^ 2 - 14 * σ * ρ - σ - 3 * ρ) - 4 := by
    have e := congrArg (Nat.cast : ℕ → ℤ) h
    have es := congrArg (Nat.cast : ℕ → ℤ) hσ
    have er := congrArg (Nat.cast : ℕ → ℤ) hρ
    push_cast at e es er
    have : (3 : ℤ) * (8 * σ + 1) ^ 2 = 5 * (8 * ρ + 1) ^ 2 + 14 * (8 * ρ + 1) * (8 * σ + 1) + 4 * u ^ 2 := by
      rw [← es, ← er]; linear_combination e
    linarith
  have h16 := congrArg (Int.cast : ℤ → ZMod 16) h'
  push_cast at h16
  rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, zero_sub] at h16
  rcases sq_mod16 (u : ZMod 16) with h0 | h0 | h0 | h0 <;> rw [h0] at h16 <;> revert h16 <;> decide

/-- Class `b = 5` of the dual descent: `5s⁴ = 3r⁴ + 14r²s² + 4u²` has no solution with `r, s` odd
(2-adic obstruction: it forces `u² ≡ 5 (mod 8)`). -/
theorem no_b5 {r s u : ℕ} (hr : r % 2 = 1) (hs : s % 2 = 1)
    (h : 5 * s ^ 4 = 3 * r ^ 4 + 14 * r ^ 2 * s ^ 2 + 4 * u ^ 2) : False := by
  obtain ⟨σ, hσ⟩ := odd_sq_eq s hs
  obtain ⟨ρ, hρ⟩ := odd_sq_eq r hr
  have h' : (u : ℤ) ^ 2 = 8 * (10 * σ ^ 2 - 6 * ρ ^ 2 - 28 * σ * ρ - σ - 5 * ρ) - 3 := by
    have e := congrArg (Nat.cast : ℕ → ℤ) h
    have es := congrArg (Nat.cast : ℕ → ℤ) hσ
    have er := congrArg (Nat.cast : ℕ → ℤ) hρ
    push_cast at e es er
    have : (5 : ℤ) * (8 * σ + 1) ^ 2 = 3 * (8 * ρ + 1) ^ 2 + 14 * (8 * ρ + 1) * (8 * σ + 1) + 4 * u ^ 2 := by
      rw [← es, ← er]; linear_combination e
    linarith
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h'
  push_cast at h8
  rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, zero_sub] at h8
  rcases sq_mod8 (u : ZMod 8) with h0 | h0 | h0 <;> rw [h0] at h8 <;> revert h8 <;> decide


theorem sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.pow_mod, h]

/-- Core of class `b = 1`: from `H² = 16r⁴ + u²` with `H` odd and the sign relation between `H`, `r`, `s`,
a primitive solution of `2m⁴ + 7m²n² + 8n⁴ = □` or of the negative-definite class would follow. -/
theorem core_b1 {r s u H : ℕ} (hr0 : 0 < r) (hrs : Nat.Coprime r s) (hH : H % 2 = 1)
    (hsq : H ^ 2 = 16 * r ^ 4 + u ^ 2)
    (hsign : s ^ 2 = 2 * H + 7 * r ^ 2 ∨ s ^ 2 + 2 * H = 7 * r ^ 2) : False := by
  have hu : u % 2 = 1 := by
    have := sq_mod_two H; have := sq_mod_two u; omega
  have huH : u ≤ H := by
    have : u ^ 2 ≤ H ^ 2 := by omega
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp this
  obtain ⟨α, hα⟩ : ∃ α, H = u + 2 * α := ⟨(H - u) / 2, by omega⟩
  subst hα
  have hαβ : α * (u + α) = 4 * r ^ 4 := by nlinarith [hsq]
  -- s² is divisible by any common divisor of H and r
  have hs_dvd : ∀ p, p ∣ u + 2 * α → p ∣ r → p ∣ s ^ 2 := by
    intro p h1 h2
    have h3 : p ∣ 7 * r ^ 2 := Dvd.dvd.mul_left (dvd_pow h2 two_ne_zero) 7
    have h4 : p ∣ 2 * (u + 2 * α) := Dvd.dvd.mul_left h1 2
    rcases hsign with e | e
    · rw [e]; exact dvd_add h4 h3
    · rw [← e] at h3; exact (Nat.dvd_add_left h4).mp h3
  have hcop : Nat.Coprime α (u + α) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hpu : p ∣ u := (Nat.dvd_add_left h1).mp h2
    have hpH : p ∣ u + 2 * α := dvd_add hpu (Dvd.dvd.mul_left h1 2)
    have hp4 : p ∣ 4 * r ^ 4 := hαβ ▸ Dvd.dvd.mul_right h1 _
    rcases (Nat.Prime.dvd_mul hp).mp hp4 with h | h
    · have : p ∣ 2 ^ 2 := by norm_num; exact h
      have h2' := Nat.Prime.dvd_of_dvd_pow hp this
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
      subst this; omega
    · have hpr := Nat.Prime.dvd_of_dvd_pow hp h
      have hps := Nat.Prime.dvd_of_dvd_pow hp (hs_dvd p hpH hpr)
      have := Nat.dvd_gcd hpr hps
      rw [hrs] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  rcases Nat.mod_two_eq_zero_or_one α with hαe | hαo
  · -- β = u + α odd, α = 4 α'
    have hβo : (u + α) % 2 = 1 := by omega
    have h4 : 4 ∣ α := by
      have hc : Nat.Coprime (u + α) 4 := by
        have : Nat.Coprime (u + α) 2 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
        simpa using Nat.Coprime.pow_right 2 this
      have : 4 ∣ (u + α) * α := ⟨r ^ 4, by rw [mul_comm]; exact hαβ⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left hc.symm this
    obtain ⟨α', rfl⟩ := h4
    have h1 : α' * (u + 4 * α') = r ^ 4 := by nlinarith [hαβ]
    have hc' : Nat.Coprime α' (u + 4 * α') :=
      Nat.Coprime.coprime_dvd_left (Dvd.intro_left 4 rfl) hcop
    obtain ⟨m, hm⟩ := pow4_of_coprime_mul hc' h1
    obtain ⟨n, hn⟩ := pow4_of_coprime_mul hc'.symm (by rw [mul_comm]; exact h1)
    have hr : r = m * n := by
      apply Nat.pow_left_injective (show 4 ≠ 0 by norm_num)
      simp only; rw [← h1, hn, hm]; ring
    have hmn : Nat.Coprime m n := by
      have := hc'; rw [hn, hm] at this
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hr; omega
      · exact h
    have hH' : u + 2 * (4 * α') = 4 * m ^ 4 + n ^ 4 := by
      have : u + 4 * α' = n ^ 4 := hn
      omega
    rw [hH', hr] at hsign
    rcases hsign with e | e
    · exact no_class_two hmn.symm (w := s) (by rw [e]; ring)
    · exact no_neg_class (m := n) (n := m) (s := s) hm0 (by linarith [e])
  · -- α odd, β = 4 β'
    have h4 : 4 ∣ u + α := by
      have hc : Nat.Coprime α 4 := by
        have : Nat.Coprime α 2 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
        simpa using Nat.Coprime.pow_right 2 this
      have : 4 ∣ α * (u + α) := ⟨r ^ 4, hαβ⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left hc.symm this
    obtain ⟨β', hβ'⟩ := h4
    have h1 : α * β' = r ^ 4 := by rw [hβ'] at hαβ; nlinarith [hαβ]
    have hc' : Nat.Coprime α β' :=
      Nat.Coprime.coprime_dvd_right (by rw [hβ']; exact Dvd.intro_left 4 rfl) hcop
    obtain ⟨m, hm⟩ := pow4_of_coprime_mul hc' h1
    obtain ⟨n, hn⟩ := pow4_of_coprime_mul hc'.symm (by rw [mul_comm]; exact h1)
    have hr : r = m * n := by
      apply Nat.pow_left_injective (show 4 ≠ 0 by norm_num)
      simp only; rw [← h1, hm, hn]; ring
    have hmn : Nat.Coprime m n := by
      have := hc'; rw [hm, hn] at this
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hr; omega
      · exact h
    have hH' : u + 2 * α = m ^ 4 + 4 * n ^ 4 := by omega
    rw [hH', hr] at hsign
    rcases hsign with e | e
    · exact no_class_two hmn (w := s) (by rw [e]; ring)
    · exact no_neg_class (m := m) (n := n) (s := s) hn0 (by linarith [e])

/-- Class `b = 1` of the dual descent: `s⁴ = 15r⁴ + 14r²s² + 4u²` has no solution with `r, s` odd and
coprime. -/
theorem no_b1 {r s u : ℕ} (hr : r % 2 = 1) (hs : s % 2 = 1) (hrs : Nat.Coprime r s)
    (h : s ^ 4 = 15 * r ^ 4 + 14 * r ^ 2 * s ^ 2 + 4 * u ^ 2) : False := by
  obtain ⟨σ, hσ⟩ := odd_sq_eq s hs
  obtain ⟨ρ, hρ⟩ := odd_sq_eq r hr
  set hZ : ℤ := 4 * σ - 28 * ρ - 3 with hhZ
  have es := congrArg (Nat.cast : ℕ → ℤ) hσ
  have er := congrArg (Nat.cast : ℕ → ℤ) hρ
  have e := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at es er e
  have h2 : (2 : ℤ) * hZ = s ^ 2 - 7 * r ^ 2 := by rw [hhZ, es, er]; ring
  have hsqZ : hZ ^ 2 = 16 * (r : ℤ) ^ 4 + u ^ 2 := by
    have : (2 * hZ) ^ 2 = 64 * (r : ℤ) ^ 4 + 4 * u ^ 2 := by
      rw [h2]; linear_combination e
    linarith
  have hsq : hZ.natAbs ^ 2 = 16 * r ^ 4 + u ^ 2 := by
    have : ((hZ.natAbs ^ 2 : ℕ) : ℤ) = ((16 * r ^ 4 + u ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hsqZ
    exact_mod_cast this
  have hodd : hZ.natAbs % 2 = 1 := by
    rcases Int.natAbs_eq hZ with h' | h' <;> omega
  refine core_b1 (Nat.pos_of_ne_zero (by omega)) hrs hodd hsq ?_
  rcases le_or_lt 0 hZ with h' | h'
  · left
    have : ((s ^ 2 : ℕ) : ℤ) = ((2 * hZ.natAbs + 7 * r ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [abs_of_nonneg h']; linarith
    exact_mod_cast this
  · right
    have : ((s ^ 2 + 2 * hZ.natAbs : ℕ) : ℤ) = ((7 * r ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [abs_of_neg h']; linarith
    exact_mod_cast this


theorem coprime_of_odd_two {a : ℕ} (ha : a % 2 = 1) (j : ℕ) : Nat.Coprime a (2 ^ j) :=
  Nat.Coprime.pow_right j
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))

/-- Core of class `b = 15`: `u² = 4αγ(4α² + 7αγ + 4γ²)` with `α` odd, `γ` even, coprime, gives a new
primitive solution `(m, n)` of `m⁴ + 7m²n² + 16n⁴ = □` with `α = m²`, `γ = 4n²`. -/
theorem core_b15 {α γ u : ℕ} (hαo : α % 2 = 1) (hγe : γ % 2 = 0) (hcop : Nat.Coprime α γ)
    (h : u ^ 2 = 4 * α * γ * (4 * α ^ 2 + 7 * α * γ + 4 * γ ^ 2)) :
    ∃ m n W, α = m ^ 2 ∧ γ = 4 * n ^ 2 ∧ Nat.Coprime m n ∧
      m ^ 4 + 7 * m ^ 2 * n ^ 2 + 16 * n ^ 4 = W ^ 2 := by
  obtain ⟨γ', rfl⟩ : ∃ γ', γ = 2 * γ' := ⟨γ / 2, by omega⟩
  have hcop' : Nat.Coprime α γ' := Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 rfl) hcop
  obtain ⟨u₁, -, hu₁⟩ := sq_cancel (n := 4) (by norm_num)
    (show u ^ 2 = 4 ^ 2 * (α * γ' * (2 * α ^ 2 + 7 * α * γ' + 8 * γ' ^ 2)) by rw [h]; ring)
  have hαY : ∀ c, Nat.Coprime α c → ∀ (j t : ℕ), Nat.Coprime α (2 ^ j * c ^ 2 + t * α) := by
    intro c hc j t
    rw [Nat.coprime_add_mul_right_right]
    exact Nat.Coprime.mul_right (coprime_of_odd_two hαo j) (Nat.Coprime.pow_right 2 hc)
  rcases Nat.mod_two_eq_zero_or_one γ' with hγ'e | hγ'o
  · obtain ⟨γ'', rfl⟩ : ∃ γ'', γ' = 2 * γ'' := ⟨γ' / 2, by omega⟩
    have hc'' : Nat.Coprime α γ'' := Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 rfl) hcop'
    obtain ⟨u₂, -, hu₂⟩ := sq_cancel (n := 2) (by norm_num)
      (show u₁ ^ 2 = 2 ^ 2 * (α * γ'' * (α ^ 2 + 7 * α * γ'' + 16 * γ'' ^ 2)) by rw [hu₁]; ring)
    have c1 : Nat.Coprime α (α ^ 2 + 7 * α * γ'' + 16 * γ'' ^ 2) := by
      have := hαY γ'' hc'' 4 (α + 7 * γ'')
      rwa [show 2 ^ 4 * γ'' ^ 2 + (α + 7 * γ'') * α = α ^ 2 + 7 * α * γ'' + 16 * γ'' ^ 2 by ring] at this
    have c2 : Nat.Coprime γ'' (α ^ 2 + 7 * α * γ'' + 16 * γ'' ^ 2) := by
      have : Nat.Coprime γ'' (α ^ 2 + (7 * α + 16 * γ'') * γ'') := by
        rw [Nat.coprime_add_mul_right_right]; exact Nat.Coprime.pow_right 2 hc''.symm
      rwa [show α ^ 2 + (7 * α + 16 * γ'') * γ'' = α ^ 2 + 7 * α * γ'' + 16 * γ'' ^ 2 by ring] at this
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, ⟨w, hw⟩⟩ := sq_of_coprime3 hc'' c1 c2 hu₂.symm
    refine ⟨m, n, w, hm, by rw [hn]; ring, ?_, ?_⟩
    · have := hc''; rw [hm, hn] at this
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    · rw [← hw, hm, hn]; ring
  · exfalso
    have c1 : Nat.Coprime α (2 * α ^ 2 + 7 * α * γ' + 8 * γ' ^ 2) := by
      have := hαY γ' hcop' 3 (2 * α + 7 * γ')
      rwa [show 2 ^ 3 * γ' ^ 2 + (2 * α + 7 * γ') * α = 2 * α ^ 2 + 7 * α * γ' + 8 * γ' ^ 2 by ring] at this
    have c2 : Nat.Coprime γ' (2 * α ^ 2 + 7 * α * γ' + 8 * γ' ^ 2) := by
      have : Nat.Coprime γ' (2 * α ^ 2 + (7 * α + 8 * γ') * γ') := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right (by simpa using coprime_of_odd_two hγ'o 1)
          (Nat.Coprime.pow_right 2 hcop'.symm)
      rwa [show 2 * α ^ 2 + (7 * α + 8 * γ') * γ' = 2 * α ^ 2 + 7 * α * γ' + 8 * γ' ^ 2 by ring] at this
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, ⟨w, hw⟩⟩ := sq_of_coprime3 hcop' c1 c2 hu₁.symm
    have hmn : Nat.Coprime m n := by
      have := hcop'; rw [hm, hn] at this
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    exact no_class_two hmn (w := w) (by rw [← hw, hm, hn]; ring)

/-- Class `b = 15` of the dual descent: a solution of `15s⁴ = r⁴ + 14r²s² + 4u²` with `r, s` odd and
coprime and `u > 0` yields a primitive solution `(m, n)` of `m⁴ + 7m²n² + 16n⁴ = □` with `m` odd,
`n > 0`, `2m² ≤ s + r`, `8n² ≤ s + r`. -/
theorem case_b15 {r s u : ℕ} (hr : r % 2 = 1) (hs : s % 2 = 1) (hrs : Nat.Coprime r s)
    (hu : 0 < u) (h : 15 * s ^ 4 = r ^ 4 + 14 * r ^ 2 * s ^ 2 + 4 * u ^ 2) :
    ∃ m n W, m % 2 = 1 ∧ 0 < n ∧ Nat.Coprime m n ∧
      m ^ 4 + 7 * m ^ 2 * n ^ 2 + 16 * n ^ 4 = W ^ 2 ∧ 2 * m ^ 2 ≤ s + r ∧ 8 * n ^ 2 ≤ s + r := by
  have hlt : r < s := by
    by_contra hle
    push_neg at hle
    have h1 : s ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hle 2
    have h2 : s ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hle 4
    have h3 : s ^ 2 * s ^ 2 ≤ r ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ h1
    have h4 : 0 < u ^ 2 := by positivity
    nlinarith
  obtain ⟨α, rfl⟩ : ∃ α, s = r + 2 * α := ⟨(s - r) / 2, by omega⟩
  have hα0 : 0 < α := by omega
  have hcop : Nat.Coprime α (r + α) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hpr : p ∣ r := (Nat.dvd_add_left h1).mp h2
    have hps : p ∣ r + 2 * α := dvd_add hpr (Dvd.dvd.mul_left h1 2)
    have := Nat.dvd_gcd hpr hps
    rw [hrs] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have key : u ^ 2 = 4 * α * (r + α) * (4 * α ^ 2 + 7 * α * (r + α) + 4 * (r + α) ^ 2) := by
    have : 4 * u ^ 2 = 4 * (4 * α * (r + α) * (4 * α ^ 2 + 7 * α * (r + α) + 4 * (r + α) ^ 2)) := by
      zify at h ⊢; linear_combination -h
    omega
  rcases Nat.mod_two_eq_zero_or_one α with hαe | hαo
  · -- α even, γ = r + α odd
    have hγo : (r + α) % 2 = 1 := by omega
    obtain ⟨m, n, W, hm, hn, hmn, hW⟩ := core_b15 (u := u) hγo hαe hcop.symm (by rw [key]; ring)
    refine ⟨m, n, W, ?_, ?_, hmn, hW, ?_, ?_⟩
    · have := sq_mod_two m; omega
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; omega
      · exact h0
    · omega
    · omega
  · have hγe : (r + α) % 2 = 0 := by omega
    obtain ⟨m, n, W, hm, hn, hmn, hW⟩ := core_b15 (u := u) hαo hγe hcop key
    refine ⟨m, n, W, ?_, ?_, hmn, hW, ?_, ?_⟩
    · have := sq_mod_two m; omega
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; omega
      · exact h0
    · omega
    · omega


theorem coprime_pow_pow_iff {m n : ℕ} (h : Nat.Coprime (m ^ 4) (n ^ 4)) : Nat.Coprime m n :=
  (Nat.coprime_pow_left_iff (by norm_num) _ _).mp ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp h)

/-- Splitting `A · B = 15 k⁴` with `gcd(A, B) = 1`. -/
theorem split15 {A B k : ℕ} (hAB : Nat.Coprime A B) (h : A * B = 15 * k ^ 4) :
    ∃ a b r s, a * b = 15 ∧ A = a * r ^ 4 ∧ B = b * s ^ 4 ∧ r * s = k ∧ Nat.Coprime r s := by
  set a := Nat.gcd A 15 with ha
  have ha0 : 0 < a := Nat.gcd_pos_of_pos_right _ (by norm_num)
  obtain ⟨A', hA'⟩ : a ∣ A := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : a ∣ 15 := Nat.gcd_dvd_right _ _
  have hcop1 : Nat.Coprime A' b := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := 15) ha0
    rw [← ha] at this
    have e1 : A / a = A' := by rw [hA']; exact Nat.mul_div_cancel_left _ ha0
    have e2 : 15 / a = b := by rw [hb]; exact Nat.mul_div_cancel_left _ ha0
    rwa [e1, e2] at this
  have h1 : A' * B = b * k ^ 4 := by
    apply Nat.eq_of_mul_eq_mul_left ha0
    calc a * (A' * B) = A * B := by rw [hA']; ring
      _ = 15 * k ^ 4 := h
      _ = a * (b * k ^ 4) := by rw [hb]; ring
  have hbB : b ∣ B := Nat.Coprime.dvd_of_dvd_mul_left hcop1.symm ⟨k ^ 4, h1⟩
  obtain ⟨B', hB'⟩ := hbB
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hb; omega
    · exact h0
  have h2 : A' * B' = k ^ 4 := by
    apply Nat.eq_of_mul_eq_mul_left hb0
    calc b * (A' * B') = A' * B := by rw [hB']; ring
      _ = b * k ^ 4 := h1
  have hcop2 : Nat.Coprime A' B' :=
    Nat.Coprime.coprime_dvd_right (Dvd.intro_left b hB'.symm)
      (Nat.Coprime.coprime_dvd_left (Dvd.intro_left a hA'.symm) hAB)
  obtain ⟨r, hr⟩ := pow4_of_coprime_mul hcop2 h2
  obtain ⟨s, hs⟩ := pow4_of_coprime_mul hcop2.symm (by rw [mul_comm]; exact h2)
  refine ⟨a, b, r, s, hb.symm, by rw [hA', hr], by rw [hB', hs], ?_, ?_⟩
  · apply Nat.pow_left_injective (show 4 ≠ 0 by norm_num)
    simp only; rw [← h2, hr, hs]; ring
  · rw [hr, hs] at hcop2; exact coprime_pow_pow_iff hcop2

/-- First descent step (the 2-isogeny `E → E'`): a primitive solution of `u⁴ + 7u²k² + 16k⁴ = W²`
with `k` odd gives `a b r s` with `ab = 15`, `rs = k`, `gcd(r, s) = 1` and
`b s⁴ = a r⁴ + 14 r²s² + 4u²`. -/
theorem step_split {u k W : ℕ} (hk : k % 2 = 1) (hcop : Nat.Coprime u k)
    (h : u ^ 4 + 7 * u ^ 2 * k ^ 2 + 16 * k ^ 4 = W ^ 2) :
    ∃ a b r s, a * b = 15 ∧ r * s = k ∧ Nat.Coprime r s ∧
      b * s ^ 4 = a * r ^ 4 + 14 * r ^ 2 * s ^ 2 + 4 * u ^ 2 := by
  set S := 2 * u ^ 2 + 7 * k ^ 2 with hS
  have hk0 : 0 < k := by omega
  have hsq : (2 * W) ^ 2 = S ^ 2 + 15 * k ^ 4 := by rw [hS]; nlinarith [h]
  have hlt : S < 2 * W := by
    have : S ^ 2 < (2 * W) ^ 2 := by rw [hsq]; have := pow_pos hk0 4; omega
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
  obtain ⟨A, hA⟩ : ∃ A, 2 * W = S + A := ⟨2 * W - S, by omega⟩
  have hAB : A * (A + 2 * S) = 15 * k ^ 4 := by
    rw [hA] at hsq; nlinarith [hsq]
  have hSodd : S % 2 = 1 := by
    have : (7 * k ^ 2) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hk]
    omega
  have hAodd : A % 2 = 1 := by omega
  have hcopAB : Nat.Coprime A (A + 2 * S) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have h2S : p ∣ 2 * S := (Nat.dvd_add_right h1).mp h2
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hpS : p ∣ S := by
      rcases (Nat.Prime.dvd_mul hp).mp h2S with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
      · exact h
    have h15 : p ∣ 15 * k ^ 4 := hAB ▸ Dvd.dvd.mul_right h1 _
    by_cases hpk : p ∣ k
    · have h7 : p ∣ 7 * k ^ 2 := Dvd.dvd.mul_left (dvd_pow hpk two_ne_zero) 7
      have hpu2 : p ∣ 2 * u ^ 2 := (Nat.dvd_add_left h7).mp (hS ▸ hpS)
      have hpu : p ∣ u := by
        rcases (Nat.Prime.dvd_mul hp).mp hpu2 with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
        · exact Nat.Prime.dvd_of_dvd_pow hp h
      have := Nat.dvd_gcd hpu hpk
      rw [hcop] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · have hcpk : Nat.Coprime (p ^ 2) (k ^ 4) :=
        Nat.Coprime.pow 2 4 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk)
      have hp2d : p ^ 2 ∣ 15 * k ^ 4 := by
        rw [← hAB, pow_two]; exact Nat.mul_dvd_mul h1 h2
      have : p ^ 2 ∣ 15 := hcpk.dvd_of_dvd_mul_right hp2d
      have hle : p ^ 2 ≤ 15 := Nat.le_of_dvd (by norm_num) this
      have hp1 := hp.two_le
      have hp3 : p ≤ 3 := by nlinarith
      interval_cases p
      · exact hp2 rfl
      · norm_num at this
  obtain ⟨a, b, r, s, hab, hAr, hBs, hrs, hcoprs⟩ := split15 hcopAB hAB
  refine ⟨a, b, r, s, hab, hrs, hcoprs, ?_⟩
  rw [← hBs, hAr, hS, ← hrs]; ring

/-- **Infinite descent.** There is no solution of `u⁴ + 7u²k² + 16k⁴ = W²` with `u > 0`, `k` odd and
`gcd(u, k) = 1`. -/
theorem no_solution_odd : ∀ k, k % 2 = 1 → ∀ u W, 0 < u → Nat.Coprime u k →
    u ^ 4 + 7 * u ^ 2 * k ^ 2 + 16 * k ^ 4 = W ^ 2 → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk u W hu hcop h
    obtain ⟨a, b, r, s, hab, hrs, hcoprs, heq⟩ := step_split hk hcop h
    have hodd : Odd r ∧ Odd s := Nat.odd_mul.mp (by rw [hrs]; exact Nat.odd_iff.mpr hk)
    have hr : r % 2 = 1 := Nat.odd_iff.mp hodd.1
    have hs : s % 2 = 1 := Nat.odd_iff.mp hodd.2
    have ha : a ∣ 15 := ⟨b, hab.symm⟩
    have hale : a ≤ 15 := Nat.le_of_dvd (by norm_num) ha
    interval_cases a <;> norm_num at ha
    · -- a = 1, b = 15
      have hb : b = 15 := by omega
      subst hb
      obtain ⟨m, n, W₁, hm, hn, hmn, hW₁, hb1, hb2⟩ :=
        case_b15 hr hs hcoprs hu (by linarith [heq])
      have hr1 : 1 ≤ r := by omega
      have hs1 : 1 ≤ s := by omega
      have hk2 : s + r ≤ 2 * k := by rw [← hrs]; nlinarith
      rcases Nat.mod_two_eq_zero_or_one n with hne | hno
      · -- n even: swap to (4n, m), odd denominator m
        have hmk : m < k := by
          have hm2 : m ^ 2 ≤ k := by omega
          have hk2' : 2 ≤ k := by
            by_contra hlt; push_neg at hlt
            have : 8 * n ^ 2 ≤ 2 := by omega
            have : n ^ 2 ≥ 1 := Nat.one_le_pow _ _ hn
            omega
          have : m ^ 2 < k ^ 2 := by nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
        refine ih m hmk hm (4 * n) (4 * W₁) (by omega) ?_ ?_
        · exact Nat.Coprime.mul (by simpa using coprime_of_odd_two hm 2 : Nat.Coprime m 4).symm hmn.symm
        · rw [show (4 * W₁) ^ 2 = 16 * W₁ ^ 2 by ring, ← hW₁]; ring
      · have hnk : n < k := by
          have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
          have h2 : n ^ 2 < k := by omega
          have : n ^ 2 < k ^ 2 := lt_of_lt_of_le h2 (Nat.le_self_pow two_ne_zero k)
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
        exact ih n hnk hno m W₁ (by omega) hmn hW₁
    · -- a = 3, b = 5
      have hb : b = 5 := by omega
      subst hb
      exact no_b5 hr hs heq
    · -- a = 5, b = 3
      have hb : b = 3 := by omega
      subst hb
      exact no_b3 hr hs heq
    · -- a = 15, b = 1
      have hb : b = 1 := by omega
      subst hb
      exact no_b1 (u := u) hr hs hcoprs (by linarith [heq])

/-- No solution of `u⁴ + 7u²k² + 16k⁴ = W²` with `u > 0`, `k > 0`, `gcd(u, k) = 1`. -/
theorem no_solution {u k W : ℕ} (hu : 0 < u) (hk : 0 < k) (hcop : Nat.Coprime u k)
    (h : u ^ 4 + 7 * u ^ 2 * k ^ 2 + 16 * k ^ 4 = W ^ 2) : False := by
  rcases Nat.mod_two_eq_zero_or_one k with hke | hko
  · have huo : u % 2 = 1 := by
      by_contra hu2
      have h2u : 2 ∣ u := by omega
      have h2k : 2 ∣ k := by omega
      have := Nat.dvd_gcd h2u h2k
      rw [hcop] at this; omega
    refine no_solution_odd u huo (4 * k) (4 * W) (by omega) ?_ ?_
    · exact Nat.Coprime.mul (by simpa using coprime_of_odd_two huo 2 : Nat.Coprime u 4).symm hcop.symm
    · rw [show (4 * W) ^ 2 = 16 * W ^ 2 by ring, ← h]; ring
  · exact no_solution_odd k hko u W hu hcop h


/-- Square-class reduction for the first descent map `x ↦ x mod ℚ×²`: if `x = a/k²` in lowest terms is
the `x`-coordinate of a point of `Y² = X(X² + 7X + 16)`, then `a` is a square `u²` and
`u⁴ + 7u²k² + 16k⁴` is a square. (Classes `2`, `8` are excluded mod 3; negative classes cannot occur
because `a > 0`.) -/
theorem classify {a k c : ℕ} (hak : Nat.Coprime a k)
    (h : a * (a ^ 2 + 7 * a * k ^ 2 + 16 * k ^ 4) = c ^ 2) :
    ∃ u W, a = u ^ 2 ∧ u ^ 4 + 7 * u ^ 2 * k ^ 2 + 16 * k ^ 4 = W ^ 2 := by
  have hcopk : ∀ {a' : ℕ}, a' ∣ a → Nat.Coprime a' k := fun h' => Nat.Coprime.coprime_dvd_left h' hak
  have kodd_of_even : 2 ∣ a → k % 2 = 1 := by
    intro h2
    by_contra hk2
    have : 2 ∣ k := by omega
    have := Nat.dvd_gcd h2 this
    rw [hak] at this; omega
  rcases (by omega : a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 ∨ a % 16 = 0) with
    h1 | h2 | h4 | h8 | h16
  · -- a odd
    have hc : Nat.Coprime a (a ^ 2 + 7 * a * k ^ 2 + 16 * k ^ 4) := by
      have : Nat.Coprime a (2 ^ 4 * k ^ 4 + (a + 7 * k ^ 2) * a) := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right (coprime_of_odd_two h1 4) (Nat.Coprime.pow_right 4 hak)
      rwa [show 2 ^ 4 * k ^ 4 + (a + 7 * k ^ 2) * a = a ^ 2 + 7 * a * k ^ 2 + 16 * k ^ 4 by ring] at this
    obtain ⟨u, hu⟩ := sq_of_coprime_mul hc h
    obtain ⟨W, hW⟩ := sq_of_coprime_mul hc.symm (by rw [mul_comm]; exact h)
    exact ⟨u, W, hu, by rw [← hW, hu]; ring⟩
  · -- a = 2 a₁, a₁ odd : class 2, impossible
    exfalso
    obtain ⟨a₁, rfl⟩ : ∃ a₁, a = 2 * a₁ := ⟨a / 2, by omega⟩
    have ha₁ : a₁ % 2 = 1 := by omega
    have hk1 := kodd_of_even (Dvd.intro _ rfl)
    obtain ⟨c₁, -, hc₁⟩ := sq_cancel (n := 2) (by norm_num)
      (show c ^ 2 = 2 ^ 2 * (a₁ * (2 * a₁ ^ 2 + 7 * a₁ * k ^ 2 + 8 * k ^ 4)) by rw [← h]; ring)
    have hck := hcopk (Dvd.intro_left 2 rfl)
    have hc : Nat.Coprime a₁ (2 * a₁ ^ 2 + 7 * a₁ * k ^ 2 + 8 * k ^ 4) := by
      have : Nat.Coprime a₁ (2 ^ 3 * k ^ 4 + (2 * a₁ + 7 * k ^ 2) * a₁) := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right (coprime_of_odd_two ha₁ 3) (Nat.Coprime.pow_right 4 hck)
      rwa [show 2 ^ 3 * k ^ 4 + (2 * a₁ + 7 * k ^ 2) * a₁ = 2 * a₁ ^ 2 + 7 * a₁ * k ^ 2 + 8 * k ^ 4 by ring] at this
    obtain ⟨m, hm⟩ := sq_of_coprime_mul hc hc₁.symm
    obtain ⟨w, hw⟩ := sq_of_coprime_mul hc.symm (by rw [mul_comm]; exact hc₁.symm)
    have hmk : Nat.Coprime m k := by
      have := hck; rw [hm] at this; exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp this
    exact no_class_two hmk (w := w) (by rw [← hw, hm]; ring)
  · -- a = 4 a₂, a₂ odd : a = (2m)²
    obtain ⟨a₂, rfl⟩ : ∃ a₂, a = 4 * a₂ := ⟨a / 4, by omega⟩
    have ha₂ : a₂ % 2 = 1 := by omega
    obtain ⟨c₂, -, hc₂⟩ := sq_cancel (n := 4) (by norm_num)
      (show c ^ 2 = 4 ^ 2 * (a₂ * (4 * a₂ ^ 2 + 7 * a₂ * k ^ 2 + 4 * k ^ 4)) by rw [← h]; ring)
    have hck := hcopk (Dvd.intro_left 4 rfl)
    have hc : Nat.Coprime a₂ (4 * a₂ ^ 2 + 7 * a₂ * k ^ 2 + 4 * k ^ 4) := by
      have : Nat.Coprime a₂ (2 ^ 2 * k ^ 4 + (4 * a₂ + 7 * k ^ 2) * a₂) := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right (coprime_of_odd_two ha₂ 2) (Nat.Coprime.pow_right 4 hck)
      rwa [show 2 ^ 2 * k ^ 4 + (4 * a₂ + 7 * k ^ 2) * a₂ = 4 * a₂ ^ 2 + 7 * a₂ * k ^ 2 + 4 * k ^ 4 by ring] at this
    obtain ⟨m, hm⟩ := sq_of_coprime_mul hc hc₂.symm
    obtain ⟨w, hw⟩ := sq_of_coprime_mul hc.symm (by rw [mul_comm]; exact hc₂.symm)
    exact ⟨2 * m, 2 * w, by rw [hm]; ring, by
      rw [show (2 * w) ^ 2 = 4 * w ^ 2 by ring, ← hw, hm]; ring⟩
  · -- a = 8 a₃, a₃ odd : class 2, impossible
    exfalso
    obtain ⟨a₃, rfl⟩ : ∃ a₃, a = 8 * a₃ := ⟨a / 8, by omega⟩
    have ha₃ : a₃ % 2 = 1 := by omega
    have hk1 := kodd_of_even (Dvd.intro (4 * a₃) (by ring))
    obtain ⟨c₃, -, hc₃⟩ := sq_cancel (n := 8) (by norm_num)
      (show c ^ 2 = 8 ^ 2 * (a₃ * (8 * a₃ ^ 2 + 7 * a₃ * k ^ 2 + 2 * k ^ 4)) by rw [← h]; ring)
    have hck := hcopk (Dvd.intro_left 8 rfl)
    have hc : Nat.Coprime a₃ (8 * a₃ ^ 2 + 7 * a₃ * k ^ 2 + 2 * k ^ 4) := by
      have : Nat.Coprime a₃ (2 ^ 1 * k ^ 4 + (8 * a₃ + 7 * k ^ 2) * a₃) := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.mul_right (coprime_of_odd_two ha₃ 1) (Nat.Coprime.pow_right 4 hck)
      rwa [show 2 ^ 1 * k ^ 4 + (8 * a₃ + 7 * k ^ 2) * a₃ = 8 * a₃ ^ 2 + 7 * a₃ * k ^ 2 + 2 * k ^ 4 by ring] at this
    obtain ⟨m, hm⟩ := sq_of_coprime_mul hc hc₃.symm
    obtain ⟨w, hw⟩ := sq_of_coprime_mul hc.symm (by rw [mul_comm]; exact hc₃.symm)
    have hmk : Nat.Coprime m k := by
      have := hck; rw [hm] at this; exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp this
    exact no_class_two hmk.symm (w := w) (by rw [← hw, hm]; ring)
  · -- a = 16 a₄ : a = (4m)²
    obtain ⟨a₄, rfl⟩ : ∃ a₄, a = 16 * a₄ := ⟨a / 16, by omega⟩
    obtain ⟨c₄, -, hc₄⟩ := sq_cancel (n := 16) (by norm_num)
      (show c ^ 2 = 16 ^ 2 * (a₄ * (16 * a₄ ^ 2 + 7 * a₄ * k ^ 2 + k ^ 4)) by rw [← h]; ring)
    have hck := hcopk (Dvd.intro_left 16 rfl)
    have hc : Nat.Coprime a₄ (16 * a₄ ^ 2 + 7 * a₄ * k ^ 2 + k ^ 4) := by
      have : Nat.Coprime a₄ (k ^ 4 + (16 * a₄ + 7 * k ^ 2) * a₄) := by
        rw [Nat.coprime_add_mul_right_right]
        exact Nat.Coprime.pow_right 4 hck
      rwa [show k ^ 4 + (16 * a₄ + 7 * k ^ 2) * a₄ = 16 * a₄ ^ 2 + 7 * a₄ * k ^ 2 + k ^ 4 by ring] at this
    obtain ⟨m, hm⟩ := sq_of_coprime_mul hc hc₄.symm
    obtain ⟨w, hw⟩ := sq_of_coprime_mul hc.symm (by rw [mul_comm]; exact hc₄.symm)
    exact ⟨4 * m, 4 * w, by rw [hm]; ring, by
      rw [show (4 * w) ^ 2 = 16 * w ^ 2 by ring, ← hw, hm]; ring⟩

/-- `b³ = f²` forces `b` to be a perfect square. -/
theorem sq_of_cube_eq_sq {b f : ℕ} (hb : 0 < b) (h : b ^ 3 = f ^ 2) : ∃ k, b = k ^ 2 := by
  have hd : b ∣ f := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨b, by rw [← h]; ring⟩
  obtain ⟨k, rfl⟩ := hd
  refine ⟨k, ?_⟩
  have : b ^ 2 * b = b ^ 2 * k ^ 2 := by rw [← mul_pow, ← h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

/-- Every rational point of the shifted model `Y² = X(X² + 7X + 16)` has `X = 0`. -/
theorem shifted_X_eq_zero {X Y : ℚ} (h : Y ^ 2 = X * (X ^ 2 + 7 * X + 16)) : X = 0 := by
  by_contra hX
  have hq : 0 < X ^ 2 + 7 * X + 16 := by nlinarith [sq_nonneg (2 * X + 7)]
  have hXpos : 0 < X := by
    rcases lt_or_gt_of_ne hX with hneg | hpos
    · have : X * (X ^ 2 + 7 * X + 16) < 0 := mul_neg_of_neg_of_pos hneg hq
      nlinarith [sq_nonneg Y]
    · exact hpos
  -- integer data
  set a : ℕ := X.num.natAbs with ha
  set b : ℕ := X.den with hb
  set c : ℕ := Y.num.natAbs with hc
  set f : ℕ := Y.den with hf
  have hnum : 0 < X.num := Rat.num_pos.mpr hXpos
  have haZ : (a : ℤ) = X.num := by rw [ha]; exact Int.natAbs_of_nonneg hnum.le
  have hb0 : 0 < b := X.den_pos
  have hf0 : 0 < f := Y.den_pos
  have ha0 : 0 < a := by omega
  have hab : Nat.Coprime a b := X.reduced
  have hcf : Nat.Coprime c f := Y.reduced
  have hXq : X = (a : ℚ) / b := by
    rw [ha, hb]; nth_rewrite 1 [← Rat.num_div_den X]; congr 1
    rw [← haZ]; rfl
  have hc2 : (c : ℚ) ^ 2 = (Y.num : ℚ) ^ 2 := by
    have : ((c : ℤ) : ℚ) = ((|Y.num| : ℤ) : ℚ) := by rw [hc, Int.natCast_natAbs]
    rw [show (c : ℚ) = ((c : ℤ) : ℚ) by norm_cast, this, Int.cast_abs, sq_abs]
  have hYsq : Y ^ 2 = (c : ℚ) ^ 2 / (f : ℚ) ^ 2 := by
    rw [hc2, hf]; nth_rewrite 1 [← Rat.num_div_den Y]; rw [div_pow]
  have hN : c ^ 2 * b ^ 3 = f ^ 2 * (a * (a ^ 2 + 7 * a * b + 16 * b ^ 2)) := by
    have hbq : (b : ℚ) ≠ 0 := by positivity
    have hfq : (f : ℚ) ≠ 0 := by positivity
    rw [hXq, hYsq] at h
    field_simp at h
    have : ((c ^ 2 * b ^ 3 : ℕ) : ℚ) * b = ((f ^ 2 * (a * (a ^ 2 + 7 * a * b + 16 * b ^ 2)) : ℕ) : ℚ) * b := by
      push_cast; linear_combination h
    exact_mod_cast mul_right_cancel₀ hbq this
  have hZcop : Nat.Coprime (b ^ 3) (a * (a ^ 2 + 7 * a * b + 16 * b ^ 2)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right hab.symm
    have : Nat.Coprime b (a ^ 2 + (7 * a + 16 * b) * b) := by
      rw [Nat.coprime_add_mul_right_right]; exact Nat.Coprime.pow_right 2 hab.symm
    rwa [show a ^ 2 + (7 * a + 16 * b) * b = a ^ 2 + 7 * a * b + 16 * b ^ 2 by ring] at this
  have h1 : f ^ 2 ∣ b ^ 3 :=
    (Nat.Coprime.pow 2 2 hcf.symm).dvd_of_dvd_mul_left ⟨_, hN⟩
  have h2 : b ^ 3 ∣ f ^ 2 :=
    hZcop.dvd_of_dvd_mul_right ⟨c ^ 2, by rw [mul_comm] at hN; linarith [hN]⟩
  have hfb : b ^ 3 = f ^ 2 := Nat.dvd_antisymm h2 h1
  have hcZ : c ^ 2 = a * (a ^ 2 + 7 * a * b + 16 * b ^ 2) := by
    rw [← hfb, mul_comm] at hN
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hN
  obtain ⟨k, hk⟩ := sq_of_cube_eq_sq hb0 hfb
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk; omega
    · exact h0
  have hak : Nat.Coprime a k := by
    have := hab; rw [hk] at this; exact (Nat.coprime_pow_right_iff (by norm_num) _ _).mp this
  obtain ⟨u, W, hu, hW⟩ := classify hak (c := c) (by rw [hcZ, hk]; ring)
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0] at hu; omega
    · exact h0
  have huk : Nat.Coprime u k := by
    have := hak; rw [hu] at this; exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp this
  exact no_solution hu0 hk0 huk hW

/-- **Main theorem.** The only affine rational point of `E : y² = x³ + x² - 12` is `(2, 0)`. -/
theorem rational_points_E (x y : ℚ) (h : y ^ 2 = x ^ 3 + x ^ 2 - 12) : x = 2 ∧ y = 0 := by
  have hs : y ^ 2 = (x - 2) * ((x - 2) ^ 2 + 7 * (x - 2) + 16) := by linear_combination h
  have hX := shifted_X_eq_zero hs
  have hx : x = 2 := by linarith
  refine ⟨hx, ?_⟩
  rw [hX, zero_mul] at hs
  exact pow_eq_zero_iff (two_ne_zero) |>.mp hs

/-- **Dual curve.** Every rational point `(x, y)` of `E' : y² = x³ - 14x² - 15x` is one of the
2-torsion points `(0, 0)`, `(-1, 0)`, `(15, 0)`. Proof: the dual isogeny
`(x, y) ↦ (y²/(4x²), y(-15 - x²)/(8x²))` maps such a point with `x ≠ 0` to a point of
`Y² = X(X² + 7X + 16)`, whose `X`-coordinate must vanish by `shifted_X_eq_zero`. -/
theorem rational_points_E' (x y : ℚ) (h : y ^ 2 = x ^ 3 - 14 * x ^ 2 - 15 * x) :
    y = 0 ∧ (x = 0 ∨ x = -1 ∨ x = 15) := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨?_, Or.inl rfl⟩
    have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hon : (y * (-15 - x ^ 2) / (8 * x ^ 2)) ^ 2 =
      (y ^ 2 / (4 * x ^ 2)) * ((y ^ 2 / (4 * x ^ 2)) ^ 2 + 7 * (y ^ 2 / (4 * x ^ 2)) + 16) := by
    have e1 : (y * (-15 - x ^ 2) / (8 * x ^ 2)) ^ 2 = y ^ 2 * (-15 - x ^ 2) ^ 2 / (8 * x ^ 2) ^ 2 := by
      ring
    rw [e1, h]; field_simp; ring
  have hX := shifted_X_eq_zero hon
  have hy : y = 0 := by
    have hx2 : (4 * x ^ 2) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at hX
    rcases hX with hX | hX
    · exact pow_eq_zero_iff two_ne_zero |>.mp hX
    · exact absurd hX hx2
  refine ⟨hy, Or.inr ?_⟩
  rw [hy] at h
  have : x * (x + 1) * (x - 15) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hx
    · left; linarith
  · right; linarith

end EllipticCurveRankZero.RationalPoints

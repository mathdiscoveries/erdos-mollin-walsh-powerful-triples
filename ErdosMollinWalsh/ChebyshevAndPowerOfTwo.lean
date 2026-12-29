/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosMollinWalsh.DescentAndMod8
public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.Polynomial.Chebyshev

public import Mathlib.Tactic.LinearCombination

/-!
# Chebyshev–Jacobi Obstruction, Cube-Middle `FLT(3)` Elimination, & 54-Digit `n = 2^a` LTE Cascade

Formalizes the Chebyshev–Jacobi obstruction, cube-middle `FLT(3)` elimination, and
deterministic Lifting-the-Exponent (`LTE`) power-of-two cascade for Erdős Problem #364.
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

1. **Chebyshev Sequences `chebT`, `chebU` & Pell Invariance**:
   - Computable structural recurrences `chebT : ℕ → ℤ → ℤ` and `chebU : ℕ → ℤ → ℤ` bridged to
     `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` (`chebT_eq_eval_T`, `chebU_eq_eval_U`).
   - Composition `chebT (m * n) x = chebT m (chebT n x)`, cosine-sum identity
     for `k ≤ m`, `2 * chebT m x * chebT k x = chebT (m + k) x + chebT (m - k) x`, odd divisibility
     `x ∣ chebT k x`, growth bound `x * (2 * x - 1) ^ (k - 1) ≤ chebT k x` for `x ≥ 2` and `k ≥ 1`, and Pell
     invariance `x ^ 2 - d * y ^ 2 = 1 → (chebT k x) ^ 2 - d * (y * chebU k x) ^ 2 = 1`.
2. **Chebyshev–Jacobi Obstruction (`chebyshev_jacobi_modulus`, `chebyshev_jacobi_not_sq_or_two_sq`)**:
   - Unconditional Quadratic Reciprocity proof: whenever `4 ≤ x`, `(4 : ℤ) ∣ x`, `Odd k`, `1 < k`,
     and `p ∣ k` for a prime `p` with `p % 8 = 3 ∨ p % 8 = 5`, there exists `M : ℕ` with `Odd M`,
     `1 < M`, `M % 8 = 7`, `jacobiSym (chebT k x) M = -1`, and `jacobiSym (2 * chebT k x) M = -1`,
     ruling out `chebT k x = X ^ 2` and `chebT k x = 2 * Z ^ 2` for all `X, Z : ℤ`.
3. **Cube-Middle `FLT(3)` Elimination (`cube_middle_reduces_to_flt3`, `no_cube_middle_div_three`,
   `cube_middle_div3_impossible`)**:
   - Exact algebraic reduction from `x ^ 3 = t_j * (4 * t_j ^ 2 - 3)` (`x ≥ 2`, `t_j ≥ 4`, `4 ∣ t_j`, `3 ∣ t_j`) to
     `(t - 1) ^ 3 + (B ^ 2) ^ 3 = t ^ 3` (`12 ≤ t`, `1 ≤ B`), combined unconditionally with
     Mathlib's `fermatLastTheoremThree`.
4. **Power-of-Two LTE Cascade (`power_of_two_even_descent`, `lte_powerful_step`,
   `power_of_two_middle_gt_10_pow_7e52`)**:
   - Even-exponent descent from `2 ^ a` (`a = 2 ^ s * u`, `Odd u`) to `3 ≤ u` and
     `IsPowerfulTriple (2 ^ u)` (`a ≠ 2 ^ s`).
   - Self-contained Lifting-the-Exponent (`LTE`) divisibility step (`lte_powerful_step`) proved
     directly from first-principles mod-`q^2` binomial expansion.
   - Pure-kernel certification (`by decide`, zero `native_decide`) of all `17` forced primes and
     their 54-digit product
     `236292118378493202900985395194819406113736590850368283 ∣ a`, forcing
     `10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10)) < 2 ^ a`.
-/

@[expose] public section

namespace ErdosMollinWalsh

open Polynomial

/-! ## 1. Chebyshev Polynomials `chebT` and `chebU`, Bridges, Growth & Pell Invariance -/

/-- Computable first-kind Chebyshev evaluation `T_k(x)` on `ℤ` (`T_0 = 1`, `T_1 = x`). -/
def chebT : ℕ → ℤ → ℤ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * chebT (k + 1) x - chebT k x

/-- Computable Pell-indexed second-kind Chebyshev evaluation `U_k(x)` on `ℤ` (`U_0 = 0`, `U_1 = 1`,
so `(x + y √d)^k = chebT k x + (y * chebU k x) √d` when `x^2 - d y^2 = 1`). -/
def chebU : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, x => 2 * x * chebU (k + 1) x - chebU k x

/-- `chebT 2 x = 2 * x ^ 2 - 1`. -/
theorem chebT_two (x : ℤ) : chebT 2 x = 2 * x ^ 2 - 1 := by
  show 2 * x * x - 1 = 2 * x ^ 2 - 1
  ring

/-- `chebT 3 x = x * (4 * x ^ 2 - 3)`. -/
theorem chebT_three (x : ℤ) : chebT 3 x = x * (4 * x ^ 2 - 3) := by
  show 2 * x * (2 * x * x - 1) - x = x * (4 * x ^ 2 - 3)
  ring

/-- Bridge between `chebT` and Mathlib's `Polynomial.Chebyshev.T ℤ`. -/
theorem chebT_eq_eval_T (k : ℕ) (x : ℤ) :
    chebT k x = (Polynomial.Chebyshev.T ℤ k).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more n ih0 ih1 =>
    have hrec : (Polynomial.Chebyshev.T ℤ ((n : ℤ) + 2)).eval x =
        2 * x * (Polynomial.Chebyshev.T ℤ ((n : ℤ) + 1)).eval x -
          (Polynomial.Chebyshev.T ℤ n).eval x := by
      rw [Polynomial.Chebyshev.T_add_two]
      simp [mul_assoc]
    calc
      chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl
      _ = 2 * x * (Polynomial.Chebyshev.T ℤ (n + 1 : ℕ)).eval x -
            (Polynomial.Chebyshev.T ℤ n).eval x := by rw [ih1, ih0]
      _ = (Polynomial.Chebyshev.T ℤ (n + 2 : ℕ)).eval x := by
            push_cast; exact hrec.symm

/-- Bridge between `chebU` and Mathlib's `Polynomial.Chebyshev.U ℤ` (`chebU k x = U_{k-1}(x)`). -/
theorem chebU_eq_eval_U (k : ℕ) (x : ℤ) :
    chebU k x = (Polynomial.Chebyshev.U ℤ ((k : ℤ) - 1)).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chebU]
  | one => simp [chebU]
  | more n ih0 ih1 =>
    have hrec : (Polynomial.Chebyshev.U ℤ (((n : ℤ) - 1) + 2)).eval x =
        2 * x * (Polynomial.Chebyshev.U ℤ (((n : ℤ) - 1) + 1)).eval x -
          (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval x := by
      rw [Polynomial.Chebyshev.U_add_two]
      simp [mul_assoc]
    calc
      chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl
      _ = 2 * x * (Polynomial.Chebyshev.U ℤ ((n + 1 : ℕ) - 1)).eval x -
            (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval x := by rw [ih1, ih0]
      _ = (Polynomial.Chebyshev.U ℤ ((n + 2 : ℕ) - 1)).eval x := by
            push_cast
            have h1 : (n : ℤ) + 1 - 1 = (n : ℤ) - 1 + 1 := by ring
            have h2 : (n : ℤ) + 2 - 1 = (n : ℤ) - 1 + 2 := by ring
            rw [h1, h2, hrec]

/-- Composition law `chebT (m * n) x = chebT m (chebT n x)`. -/
theorem chebT_mul (m n : ℕ) (x : ℤ) :
    chebT (m * n) x = chebT m (chebT n x) := by
  rw [chebT_eq_eval_T, chebT_eq_eval_T, chebT_eq_eval_T, Nat.cast_mul,
    Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]

/-- Product-to-sum identity `2 * chebT m x * chebT k x = chebT (m + k) x + chebT (m - k) x`
for `k ≤ m`. -/
theorem two_mul_chebT_mul_chebT {m k : ℕ} (hkm : k ≤ m) (x : ℤ) :
    2 * chebT m x * chebT k x = chebT (m + k) x + chebT (m - k) x := by
  have hid := congr_arg (Polynomial.eval x) (Polynomial.Chebyshev.T_mul_T ℤ m k)
  simp only [eval_mul, eval_ofNat, eval_add] at hid
  have hsub : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := (Nat.cast_sub hkm).symm
  have hadd : (m : ℤ) + (k : ℤ) = ((m + k : ℕ) : ℤ) := (Nat.cast_add m k).symm
  rw [chebT_eq_eval_T, chebT_eq_eval_T, chebT_eq_eval_T, chebT_eq_eval_T, ← hadd, ← hsub]
  exact hid

/-- Simultaneous 1-step Pell-Chebyshev recurrences for `(chebT, chebU)`. -/
theorem chebTU_step (k : ℕ) (x : ℤ) :
    chebT (k + 1) x = x * chebT k x + (x ^ 2 - 1) * chebU k x ∧
      chebU (k + 1) x = chebT k x + x * chebU k x := by
  induction k with
  | zero =>
    simp [chebT, chebU]
  | succ n ih =>
    rcases ih with ⟨ihT, ihU⟩
    refine ⟨?_, ?_⟩
    · calc
        chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl
        _ = x * chebT (n + 1) x + (x * (x * chebT n x + (x ^ 2 - 1) * chebU n x) - chebT n x) := by
              rw [← ihT]; ring
        _ = x * chebT (n + 1) x + (x ^ 2 - 1) * (chebT n x + x * chebU n x) := by ring
        _ = x * chebT (n + 1) x + (x ^ 2 - 1) * chebU (n + 1) x := by rw [← ihU]
    · calc
        chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl
        _ = (x * chebT n x + (x ^ 2 - 1) * chebU n x) + x * chebU (n + 1) x := by
              rw [ihU]; ring
        _ = chebT (n + 1) x + x * chebU (n + 1) x := by rw [← ihT]

/-- Universal polynomial Pell identity `(chebT k x) ^ 2 - (x ^ 2 - 1) * (chebU k x) ^ 2 = 1`. -/
theorem chebT_sq_sub_chebU_sq (k : ℕ) (x : ℤ) :
    (chebT k x) ^ 2 - (x ^ 2 - 1) * (chebU k x) ^ 2 = 1 := by
  induction k with
  | zero => simp [chebT, chebU]
  | succ n ih =>
    obtain ⟨hT, hU⟩ := chebTU_step n x
    rw [hT, hU]
    linear_combination ih

/-- **Pell Invariance**: if `x ^ 2 - d * y ^ 2 = 1`, then
`(chebT k x) ^ 2 - d * (y * chebU k x) ^ 2 = 1` for every `k : ℕ`. -/
theorem pell_chebyshev_invariance {d x y : ℤ} (k : ℕ) (hpell : x ^ 2 - d * y ^ 2 = 1) :
    (chebT k x) ^ 2 - d * (y * chebU k x) ^ 2 = 1 := by
  have hxy : x ^ 2 - 1 = d * y ^ 2 := by linarith
  have hid := chebT_sq_sub_chebU_sq k x
  rw [hxy] at hid
  linear_combination hid

/-- For odd `k`, `x` divides `chebT k x` in `ℤ`. -/
theorem dvd_chebT_of_odd {k : ℕ} (hk : Odd k) (x : ℤ) :
    x ∣ chebT k x := by
  rcases hk with ⟨m, rfl⟩
  induction m with
  | zero => simp [chebT]
  | succ n ih =>
    have hstep : chebT (2 * (n + 1) + 1) x =
        2 * x * chebT (2 * n + 2) x - chebT (2 * n + 1) x := rfl
    rw [hstep]
    exact dvd_sub ⟨2 * chebT (2 * n + 2) x, by ring⟩ ih

/-- Monotonicity and lower bound for `chebT` when `1 ≤ x`:
`1 ≤ chebT k x` and `chebT k x ≤ chebT (k + 1) x`. -/
theorem chebT_mono_step {x : ℤ} (hx : 1 ≤ x) (k : ℕ) :
    1 ≤ chebT k x ∧ chebT k x ≤ chebT (k + 1) x := by
  induction k with
  | zero =>
    simp [chebT, hx]
  | succ n ih =>
    rcases ih with ⟨h1, hle⟩
    refine ⟨by linarith, ?_⟩
    show chebT (n + 1) x ≤ 2 * x * chebT (n + 1) x - chebT n x
    have hpos : 0 ≤ chebT (n + 1) x := by linarith
    nlinarith

/-- **Lemma 32 (Zero-Float Chebyshev Growth Bound)**:
For all integers `x ≥ 2` and `k ≥ 1`, `x * (2 * x - 1) ^ (k - 1) ≤ chebT k x`. -/
theorem chebT_growth_lower_bound {x : ℤ} (hx : 2 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x * (2 * x - 1) ^ (k - 1) ≤ chebT k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  simp only [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    simp [chebT]
  | succ n ih =>
    obtain ⟨_, hmono⟩ := chebT_mono_step (by linarith : 1 ≤ x) n
    have hrec : chebT (1 + (n + 1)) x = 2 * x * chebT (1 + n) x - chebT n x := by
      have h1 : 1 + (n + 1) = n + 2 := by omega
      have h2 : 1 + n = n + 1 := by omega
      rw [h1, h2]; rfl
    have hbase_pos : 0 ≤ 2 * x - 1 := by linarith
    calc
      x * (2 * x - 1) ^ (n + 1)
          = (2 * x - 1) * (x * (2 * x - 1) ^ n) := by rw [pow_succ']; ring
      _ ≤ (2 * x - 1) * chebT (1 + n) x := mul_le_mul_of_nonneg_left ih hbase_pos
      _ = 2 * x * chebT (1 + n) x - chebT (1 + n) x := by ring
      _ ≤ 2 * x * chebT (1 + n) x - chebT n x := by
            have : chebT n x ≤ chebT (1 + n) x := by
              simpa [Nat.add_comm] using hmono
            linarith
      _ = chebT (1 + (n + 1)) x := hrec.symm

/-! ## 2. Theorem 33: Chebyshev–Jacobi Obstruction for `p ≡ 3, 5 (mod 8)` -/

/-- Positive 2-adic factorization helper: every `z ≥ 1` writes as `2 ^ e * v` with `Odd v`. -/
theorem exists_two_pow_mul_odd_pos {z : ℕ} (hz : 1 ≤ z) :
    ∃ e v : ℕ, Odd v ∧ 1 ≤ v ∧ z = 2 ^ e * v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set e := padicValNat 2 z
  have hdvd : 2 ^ e ∣ z := pow_padicValNat_dvd
  set v := z / 2 ^ e
  have hz_eq : z = 2 ^ e * v := (Nat.mul_div_cancel' hdvd).symm
  have hv_pos : 1 ≤ v := by
    by_contra h0
    have hv0 : v = 0 := Nat.eq_zero_of_not_pos h0
    rw [hv0, mul_zero] at hz_eq
    omega
  have hv_odd : Odd v := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2v : 2 ∣ v := by omega
    rcases h2v with ⟨t, ht⟩
    have hdvd_succ : 2 ^ (e + 1) ∣ z := ⟨t, by rw [hz_eq, ht, pow_succ]; ring⟩
    have hle : e + 1 ≤ e := (padicValNat_dvd_iff_le (by omega)).mp hdvd_succ
    omega
  exact ⟨e, v, hv_odd, hv_pos, hz_eq⟩

/-- **Theorem 33 (`chebyshev_jacobi_modulus`)**:
Whenever `4 ≤ x`, `(4 : ℤ) ∣ x`, `Odd k`, `1 < k`, and `p ∣ k` for a prime `p` with
`p % 8 = 3 ∨ p % 8 = 5`, there exists an explicit odd integer modulus `M : ℕ` with `1 < M`,
`M % 8 = 7`, and `(M : ℤ) ∣ chebT k x + chebT (k / p) x` such that
`jacobiSym (chebT k x) M = -1` and `jacobiSym (2 * chebT k x) M = -1`. -/
theorem chebyshev_jacobi_modulus {x : ℤ} {k p : ℕ}
    (hx4 : 4 ≤ x) (h4x : (4 : ℤ) ∣ x) (hk_odd : Odd k) (_hk1 : 1 < k)
    (_hp : Nat.Prime p) (hp_dvd : p ∣ k) (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    ∃ M : ℕ, Odd M ∧ 1 < M ∧ M % 8 = 7 ∧
      ((M : ℤ) ∣ chebT k x + chebT (k / p) x) ∧
      jacobiSym (chebT k x) M = -1 ∧
      jacobiSym (2 * chebT k x) M = -1 := by
  set j := k / p
  have hk_eq : k = p * j := (Nat.mul_div_cancel' hp_dvd).symm
  have hj_odd : Odd j := hk_odd.of_dvd_nat ⟨p, by rw [hk_eq, mul_comm]⟩
  have hj_pos : 1 ≤ j := by rcases hj_odd with ⟨t, ht⟩; omega
  set z := chebT j x
  have hxz : x ∣ z := dvd_chebT_of_odd hj_odd x
  have h4z : (4 : ℤ) ∣ z := h4x.trans hxz
  have hz4 : 4 ≤ z := by
    have hg := chebT_growth_lower_bound (by linarith : 2 ≤ x) hj_pos
    have hp_nonneg : 1 ≤ (2 * x - 1) ^ (j - 1) :=
      one_le_pow₀ (by linarith : 1 ≤ 2 * x - 1)
    nlinarith
  have hTk_eq : chebT k x = chebT p z := by
    rw [hk_eq, chebT_mul]
  have hex_u : ∃ u : ℕ, Odd u ∧ 1 ≤ u ∧
      (chebT (2 * u) z ∣ chebT p z + z) := by
    rcases hp8 with hp3 | hp5
    · set u := (p + 1) / 4
      have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
      have hu1 : 1 ≤ u := by omega
      have hp_sum : 2 * u + (2 * u - 1) = p := by omega
      have hp_diff : 2 * u - (2 * u - 1) = 1 := by omega
      have hcos := two_mul_chebT_mul_chebT (m := 2 * u) (k := 2 * u - 1) (by omega) z
      rw [hp_sum, hp_diff, show chebT 1 z = z from rfl] at hcos
      refine ⟨u, hu_odd, hu1, ⟨2 * chebT (2 * u - 1) z, ?_⟩⟩
      linarith
    · set u := (p - 1) / 4
      have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
      have hu1 : 1 ≤ u := by omega
      have hp_sum : (2 * u + 1) + 2 * u = p := by omega
      have hp_diff : (2 * u + 1) - 2 * u = 1 := by omega
      have hcos := two_mul_chebT_mul_chebT (m := 2 * u + 1) (k := 2 * u) (by omega) z
      rw [hp_sum, hp_diff, show chebT 1 z = z from rfl] at hcos
      refine ⟨u, hu_odd, hu1, ⟨2 * chebT (2 * u + 1) z, ?_⟩⟩
      linarith
  rcases hex_u with ⟨u, hu_odd, hu1, hMu_dvd⟩
  set w := chebT u z
  have hzw : z ∣ w := dvd_chebT_of_odd hu_odd z
  have h4w : (4 : ℤ) ∣ w := h4z.trans hzw
  have hw4 : 4 ≤ w := by
    have hg := chebT_growth_lower_bound (by linarith : 2 ≤ z) hu1
    have hp_nonneg : 1 ≤ (2 * z - 1) ^ (u - 1) :=
      one_le_pow₀ (by linarith : 1 ≤ 2 * z - 1)
    nlinarith
  have hT2u : chebT (2 * u) z = 2 * w ^ 2 - 1 := by
    rw [chebT_mul, chebT_two]
  have hM_ge31 : 31 ≤ 2 * w ^ 2 - 1 := by nlinarith
  set M : ℕ := (2 * w ^ 2 - 1).toNat
  have hM_cast : (M : ℤ) = 2 * w ^ 2 - 1 := Int.toNat_of_nonneg (by linarith)
  have hM_gt1 : 1 < M := by omega
  have hM8 : M % 8 = 7 := by
    rcases h4w with ⟨q, hq⟩
    have h32 : (M : ℤ) = 32 * q ^ 2 - 1 := by rw [hM_cast, hq]; ring
    omega
  have hM_odd : Odd M := by rw [Nat.odd_iff]; omega
  have hM_dvd_sum : (M : ℤ) ∣ chebT k x + chebT (k / p) x := by
    rw [hM_cast, ← hT2u, hTk_eq]
    exact hMu_dvd
  have hTk_mod : chebT k x % (M : ℤ) = (-z) % (M : ℤ) := by
    rcases hM_dvd_sum with ⟨c, hc⟩
    have hdiff : chebT k x = -z + (M : ℤ) * c := by
      change chebT k x + z = (M : ℤ) * c at hc
      linarith
    rw [hdiff, Int.add_mul_emod_self_left]
  set z_nat : ℕ := z.toNat
  have hz_cast : (z_nat : ℤ) = z := Int.toNat_of_nonneg (by linarith)
  have hz_pos : 1 ≤ z_nat := by omega
  obtain ⟨e, v, hv_odd, hv_pos, hzn_eq⟩ := exists_two_pow_mul_odd_pos hz_pos
  have hv_dvd_w : (v : ℤ) ∣ w := by
    have hv_z : (v : ℤ) ∣ z := by
      refine ⟨(2 : ℤ) ^ e, ?_⟩
      rw [← hz_cast, hzn_eq]
      push_cast; ring
    exact hv_z.trans hzw
  have hM_mod_v : (M : ℤ) % (v : ℤ) = (-1 : ℤ) % (v : ℤ) := by
    rcases hv_dvd_w with ⟨t, ht⟩
    have hMv : (M : ℤ) = -1 + (v : ℤ) * (2 * v * t ^ 2) := by
      rw [hM_cast, ht]; ring
    rw [hMv, Int.add_mul_emod_self_left]
  have hJ_neg1 : jacobiSym (-1) M = -1 := by
    rw [jacobiSym.at_neg_one hM_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
  have hJ_two : jacobiSym 2 M = 1 := by
    rw [jacobiSym.at_two hM_odd, ZMod.χ₈_nat_mod_eight, hM8]
    decide
  have hJ_v : jacobiSym (v : ℤ) M = 1 := by
    have hv_mod4 : v % 4 = 1 ∨ v % 4 = 3 := by
      rw [Nat.odd_iff] at hv_odd; omega
    rcases hv_mod4 with hv1 | hv3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hv1 hM_odd,
        jacobiSym.mod_left' hM_mod_v, jacobiSym.at_neg_one hv_odd,
        ZMod.χ₄_nat_one_mod_four hv1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hv3 (by omega : M % 4 = 3),
        jacobiSym.mod_left' hM_mod_v, jacobiSym.at_neg_one hv_odd,
        ZMod.χ₄_nat_three_mod_four hv3]
      norm_num
  have hJ_Tk : jacobiSym (chebT k x) M = -1 := by
    rw [jacobiSym.mod_left' hTk_mod]
    have hneg_z : (-z : ℤ) = (-1 : ℤ) * (2 : ℤ) ^ e * (v : ℤ) := by
      rw [← hz_cast, hzn_eq]; push_cast; ring
    rw [hneg_z, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
      hJ_neg1, hJ_two, one_pow, hJ_v]
    norm_num
  have hJ_2Tk : jacobiSym (2 * chebT k x) M = -1 := by
    rw [jacobiSym.mul_left, hJ_two, hJ_Tk]
    norm_num
  exact ⟨M, hM_odd, hM_gt1, hM8, hM_dvd_sum, hJ_Tk, hJ_2Tk⟩

/-- **Corollary 34 (`chebyshev_jacobi_not_sq_or_two_sq`)**:
Under the hypotheses of Theorem 33, `chebT k x` is NEVER an integer square `X ^ 2` and NEVER
twice an integer square `2 * Z ^ 2` (nor `4 * Z ^ 4`). -/
theorem chebyshev_jacobi_not_sq_or_two_sq {x : ℤ} {k p : ℕ}
    (hx4 : 4 ≤ x) (h4x : (4 : ℤ) ∣ x) (hk_odd : Odd k) (hk1 : 1 < k)
    (hp : Nat.Prime p) (hp_dvd : p ∣ k) (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    (∀ X : ℤ, chebT k x ≠ X ^ 2) ∧ (∀ Z : ℤ, chebT k x ≠ 2 * Z ^ 2) := by
  obtain ⟨M, _, _, _, _, hJ1, hJ2⟩ :=
    chebyshev_jacobi_modulus hx4 h4x hk_odd hk1 hp hp_dvd hp8
  refine ⟨fun X hX => ?_, fun Z hZ => ?_⟩
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ1
    refine ⟨(X : ZMod M), ?_⟩
    rw [hX, sq, Int.cast_mul]
  · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ2
    refine ⟨((2 * Z : ℤ) : ZMod M), ?_⟩
    have h2Z : 2 * chebT k x = (2 * Z) ^ 2 := by rw [hZ]; ring
    rw [h2Z, sq, Int.cast_mul]

/-! ## 3. Lemma 35: Cube-Middle `3 ∣ k, 3 ∣ T_{k/3}` Elimination via `fermatLastTheoremThree` -/

/-- Coprime positive integers whose product is an `r`-th power (`1 ≤ r`) are individually `r`-th
powers. -/
theorem coprime_mul_eq_pow {r m n x : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) (heq : m * n = x ^ r) :
    (∃ a : ℕ, 1 ≤ a ∧ m = a ^ r) ∧ (∃ b : ℕ, 1 ≤ b ∧ n = b ^ r) := by
  suffices ∀ (M : ℕ), 1 ≤ M → ∀ (N X : ℕ), 1 ≤ N → Nat.Coprime M N → M * N = X ^ r →
      (∃ a : ℕ, 1 ≤ a ∧ M = a ^ r) ∧ (∃ b : ℕ, 1 ≤ b ∧ N = b ^ r) from
    this m hm n x hn hcop heq
  intro M
  induction M using Nat.strong_induction_on with
  | h m ih =>
    intro hm n x hn hcop heq
    have hx_pos : 1 ≤ x := by
      by_contra hx0
      have : x = 0 := Nat.eq_zero_of_not_pos hx0
      rw [this, zero_pow (by omega)] at heq
      have : 1 ≤ m * n := Nat.mul_pos hm hn
      omega
    by_cases hm1 : m = 1
    · subst hm1
      rw [one_mul] at heq
      exact ⟨⟨1, le_refl 1, (one_pow r).symm⟩, ⟨x, hx_pos, heq⟩⟩
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
      have : Fact p.Prime := ⟨hp⟩
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      have hx0 : x ≠ 0 := by omega
      have hp_not_n : ¬ p ∣ n := fun hpn =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_m hpn)
      have hvn0 : padicValNat p n = 0 := padicValNat.eq_zero_of_not_dvd hp_not_n
      set k := padicValNat p x
      have hvm_eq : padicValNat p m = r * k := by
        have h1 : padicValNat p (m * n) = padicValNat p (x ^ r) := by rw [heq]
        rw [padicValNat.mul hm0 hn0, hvn0, add_zero, padicValNat.pow x r] at h1
        exact h1
      have hvm_ge1 : 1 ≤ padicValNat p m := one_le_padicValNat_of_dvd hm0 hp_dvd_m
      have hk_ge1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [this, mul_zero] at hvm_eq
        omega
      have hpk_dvd_x : p ^ k ∣ x := pow_padicValNat_dvd
      have hprk_dvd_m : p ^ (r * k) ∣ m := hvm_eq ▸ pow_padicValNat_dvd
      set m' := m / p ^ (r * k)
      set x' := x / p ^ k
      have hm_eq : m = p ^ (r * k) * m' := (Nat.mul_div_cancel' hprk_dvd_m).symm
      have hx_eq : x = p ^ k * x' := (Nat.mul_div_cancel' hpk_dvd_x).symm
      have hprk_gt1 : 1 < p ^ (r * k) :=
        Nat.one_lt_pow (by positivity) hp.one_lt
      have hm'_pos : 1 ≤ m' := by
        by_contra h0
        have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm'0, mul_zero] at hm_eq; omega
      have hm'_lt : m' < m := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left hm'_pos hprk_gt1
      have hcop' : Nat.Coprime m' n :=
        hcop.coprime_dvd_left (hm_eq ▸ dvd_mul_left m' (p ^ (r * k)))
      have heq' : m' * n = x' ^ r := by
        have hpow_eq : (p ^ k * x') ^ r = p ^ (r * k) * x' ^ r := by
          rw [mul_pow, ← pow_mul, mul_comm k r]
        have hfull : p ^ (r * k) * (m' * n) = p ^ (r * k) * x' ^ r := by
          calc
            p ^ (r * k) * (m' * n) = m * n := by rw [hm_eq, mul_assoc]
            _ = x ^ r := heq
            _ = (p ^ k * x') ^ r := by rw [hx_eq]
            _ = p ^ (r * k) * x' ^ r := hpow_eq
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)) hfull
      obtain ⟨⟨a', ha'1, hm'_a⟩, hb⟩ := ih m' hm'_lt hm'_pos n x' hn hcop' heq'
      refine ⟨⟨p ^ k * a', Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero k hp.ne_zero)) ha'1, ?_⟩,
        hb⟩
      rw [hm_eq, hm'_a, mul_pow, ← pow_mul, mul_comm r k]

/-- In Lemma 35, `x ^ 3 = t_j * (4 * t_j ^ 2 - 3)` with `x ≥ 2`, `t_j ≥ 4`, `4 ∣ t_j` and
`3 ∣ t_j` forces `w ^ 3 + 1 = 108 * u ^ 6` for some `u ≥ 2` and `w ≥ 1`. -/
theorem cube_middle_step1_w3 {x t_j : ℕ}
    (_hx : 2 ≤ x) (htj : 4 ≤ t_j) (h4 : 4 ∣ t_j) (h3 : 3 ∣ t_j)
    (heq : x ^ 3 = t_j * (4 * t_j ^ 2 - 3)) :
    ∃ u w : ℕ, 2 ≤ u ∧ 1 ≤ w ∧ w ^ 3 + 1 = 108 * u ^ 6 := by
  rcases h3 with ⟨s, rfl⟩
  have hs_pos : 1 ≤ s := by omega
  have h4s : 4 ∣ s := by
    have hcop34 : Nat.Coprime 4 3 := by decide
    exact hcop34.dvd_of_dvd_mul_left h4
  have hrhs_s : 3 * s * (4 * (3 * s) ^ 2 - 3) = 9 * s * (12 * s ^ 2 - 1) := by
    zify [show 3 ≤ 4 * (3 * s) ^ 2 by nlinarith, show 1 ≤ 12 * s ^ 2 by nlinarith]
    ring
  rw [hrhs_s] at heq
  have h3_x3 : 3 ∣ x ^ 3 := ⟨3 * s * (12 * s ^ 2 - 1), by
    calc
      x ^ 3 = 9 * s * (12 * s ^ 2 - 1) := heq
      _ = 3 * (3 * s * (12 * s ^ 2 - 1)) := by ring⟩
  have h3_x : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow h3_x3
  rcases h3_x with ⟨y, rfl⟩
  have hy3 : 3 * y ^ 3 = s * (12 * s ^ 2 - 1) := by
    have h27 : (3 * y) ^ 3 = 9 * (3 * y ^ 3) := by ring
    have h9 : 9 * s * (12 * s ^ 2 - 1) = 9 * (s * (12 * s ^ 2 - 1)) := by ring
    rw [h27, h9] at heq
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) heq
  have h3_prod : 3 ∣ s * (12 * s ^ 2 - 1) := ⟨y ^ 3, hy3.symm⟩
  have h3_not_fac : ¬ 3 ∣ 12 * s ^ 2 - 1 := by
    have hs2_pos : 1 ≤ 12 * s ^ 2 := by nlinarith
    have h12s : 12 * s ^ 2 = 3 * (4 * s ^ 2) := by ring
    rw [h12s]
    have h4s2 : 1 ≤ 4 * s ^ 2 := by nlinarith
    omega
  have h3_s : 3 ∣ s := (Nat.prime_three.dvd_mul.mp h3_prod).resolve_right h3_not_fac
  rcases h3_s with ⟨v, rfl⟩
  have hv4 : 4 ≤ v := by
    have hcop34 : Nat.Coprime 4 3 := by decide
    have h4v' : 4 ∣ v := hcop34.dvd_of_dvd_mul_left h4s
    have hv_pos : 1 ≤ v := by omega
    exact Nat.le_of_dvd hv_pos h4v'
  have h4v : 4 ∣ v := (by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_left h4s
  have hyv : y ^ 3 = v * (108 * v ^ 2 - 1) := by
    have h108 : 12 * (3 * v) ^ 2 = 108 * v ^ 2 := by ring
    rw [h108] at hy3
    have h3mul : 3 * v * (108 * v ^ 2 - 1) = 3 * (v * (108 * v ^ 2 - 1)) := by ring
    rw [h3mul] at hy3
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hy3
  have hv108_pos : 1 ≤ 108 * v ^ 2 - 1 := by
    have : 2 ≤ 108 * v ^ 2 := by nlinarith
    omega
  have hcop_v : Nat.Coprime v (108 * v ^ 2 - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd v (108 * v ^ 2 - 1)
    have hgv : g ∣ v := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ 108 * v ^ 2 - 1 := Nat.gcd_dvd_right _ _
    have hg_108 : g ∣ 108 * v ^ 2 :=
      (hgv.trans (dvd_pow_self v (by norm_num))).trans (dvd_mul_left _ _)
    have hg1 : g ∣ 1 := by
      have hv2_ge1 : 1 ≤ 108 * v ^ 2 := by nlinarith
      have hdiff : 108 * v ^ 2 - (108 * v ^ 2 - 1) = 1 := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hg_108 hg2
    exact Nat.eq_one_of_dvd_one hg1
  obtain ⟨⟨u, hu1, hv_u3⟩, ⟨w, hw1, hw3_eq⟩⟩ :=
    coprime_mul_eq_pow (r := 3) (by norm_num) (by omega) hv108_pos hcop_v hyv.symm
  have h2u : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow (hv_u3 ▸ (by omega : 2 ∣ v))
  have hu2 : 2 ≤ u := Nat.le_of_dvd hu1 h2u
  refine ⟨u, w, hu2, hw1, ?_⟩
  have hv2 : 108 * v ^ 2 = 108 * u ^ 6 := by rw [hv_u3]; ring
  have hv2_ge1 : 1 ≤ 108 * v ^ 2 := by nlinarith
  omega

/-- **Lemma 35 (`cube_middle_reduces_to_flt3`)**:
If `x ≥ 2`, `t_j ≥ 4`, `4 ∣ t_j`, `3 ∣ t_j`, and `x ^ 3 = t_j * (4 * t_j ^ 2 - 3)`, then there
exist integers `t ≥ 12` and `B ≥ 1` such that `(t - 1) ^ 3 + (B ^ 2) ^ 3 = t ^ 3`. -/
theorem cube_middle_reduces_to_flt3 {x t_j : ℕ}
    (hx : 2 ≤ x) (htj : 4 ≤ t_j) (h4 : 4 ∣ t_j) (h3 : 3 ∣ t_j)
    (heq : x ^ 3 = t_j * (4 * t_j ^ 2 - 3)) :
    ∃ t B : ℕ, 12 ≤ t ∧ 1 ≤ B ∧ (t - 1) ^ 3 + (B ^ 2) ^ 3 = t ^ 3 := by
  obtain ⟨u, w, hu2, _hw1, hw3_add1⟩ := cube_middle_step1_w3 hx htj h4 h3 heq
  have hw_mod3 : w % 3 = 2 := by
    have hdiv3 : 3 ∣ w ^ 3 + 1 := ⟨36 * u ^ 6, by linarith⟩
    have hm3 : (w ^ 3 + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv3
    have hrem : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
    rcases hrem with h | h | h
    · rcases Nat.dvd_of_mod_eq_zero h with ⟨q, rfl⟩
      have : (3 * q) ^ 3 + 1 = 3 * (9 * q ^ 3) + 1 := by ring
      rw [this] at hm3; omega
    · have hw_eq1 : w = 3 * (w / 3) + 1 := by omega
      have : (3 * (w / 3) + 1) ^ 3 + 1 =
          3 * (9 * (w / 3) ^ 3 + 9 * (w / 3) ^ 2 + 3 * (w / 3)) + 2 := by ring
      rw [hw_eq1, this] at hm3; omega
    · exact h
  set t := (w + 1) / 3
  have ht_pos : 1 ≤ t := by omega
  have hw_eq : w = 3 * t - 1 := by omega
  have h3t_le : 3 * t ≤ 3 * t ^ 2 := by nlinarith
  have ht_quad_pos : 1 ≤ 3 * t ^ 2 - 3 * t + 1 := by omega
  have ht_eq_12u6 : t * (3 * t ^ 2 - 3 * t + 1) = 12 * u ^ 6 := by
    have hcube : (3 * t - 1) ^ 3 + 1 = 9 * (t * (3 * t ^ 2 - 3 * t + 1)) := by
      zify [show 1 ≤ 3 * t by omega, h3t_le]
      ring
    rw [hw_eq, hcube] at hw3_add1
    have h108 : 108 * u ^ 6 = 9 * (12 * u ^ 6) := by ring
    rw [h108] at hw3_add1
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hw3_add1
  have hquad_odd : Odd (3 * t ^ 2 - 3 * t + 1) := by
    have hev : Even (t * (t - 1)) := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k - 1), by rw [hk]; ring_nf⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        rw [hk, Nat.add_sub_cancel]; ring
    rcases hev with ⟨q, hq⟩
    have hrew : 3 * t ^ 2 - 3 * t + 1 = 2 * (3 * q) + 1 := by
      have hsub : 3 * t ^ 2 - 3 * t = 3 * (t * (t - 1)) := by
        zify [ht_pos, h3t_le]; ring
      omega
    exact ⟨3 * q, hrew⟩
  have hquad_mod3 : (3 * t ^ 2 - 3 * t + 1) % 3 = 1 := by
    have h3fac : 3 * t ^ 2 - 3 * t = 3 * (t ^ 2 - t) := by
      have : t ≤ t ^ 2 := by nlinarith
      zify [this, h3t_le]; ring
    omega
  have hcop_12_quad : Nat.Coprime 12 (3 * t ^ 2 - 3 * t + 1) := by
    have hcop2 : Nat.Coprime 2 (3 * t ^ 2 - 3 * t + 1) :=
      Nat.coprime_two_left.mpr hquad_odd
    have hcop4 : Nat.Coprime 4 (3 * t ^ 2 - 3 * t + 1) := hcop2.pow_left 2
    have hcop3 : Nat.Coprime 3 (3 * t ^ 2 - 3 * t + 1) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    simpa using hcop4.mul_left hcop3
  have h12_t : 12 ∣ t :=
    hcop_12_quad.dvd_of_dvd_mul_right ⟨u ^ 6, ht_eq_12u6⟩
  rcases h12_t with ⟨t', ht'_eq⟩
  have ht'_pos : 1 ≤ t' := by omega
  have ht12 : 12 ≤ t := by omega
  have ht'_u6 : t' * (3 * t ^ 2 - 3 * t + 1) = u ^ 6 := by
    have h12mul : 12 * (t' * (3 * t ^ 2 - 3 * t + 1)) = 12 * u ^ 6 := by
      calc
        12 * (t' * (3 * t ^ 2 - 3 * t + 1))
            = (12 * t') * (3 * t ^ 2 - 3 * t + 1) := by ring
        _ = t * (3 * t ^ 2 - 3 * t + 1) := by rw [← ht'_eq]
        _ = 12 * u ^ 6 := ht_eq_12u6
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12mul
  have hcop_t_quad : Nat.Coprime t (3 * t ^ 2 - 3 * t + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd t (3 * t ^ 2 - 3 * t + 1)
    have hgt : g ∣ t := Nat.gcd_dvd_left _ _
    have hgq : g ∣ 3 * t ^ 2 - 3 * t + 1 := Nat.gcd_dvd_right _ _
    have hg_mul : g ∣ 3 * t ^ 2 - 3 * t := by
      have hfac : 3 * t ^ 2 - 3 * t = t * (3 * t - 3) := by
        zify [show 3 ≤ 3 * t by omega, h3t_le]; ring
      rw [hfac]
      exact hgt.trans (dvd_mul_right _ _)
    have hg1 : g ∣ 1 := by
      have hdiff : (3 * t ^ 2 - 3 * t + 1) - (3 * t ^ 2 - 3 * t) = 1 := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hgq hg_mul
    exact Nat.eq_one_of_dvd_one hg1
  have hcop_t'_quad : Nat.Coprime t' (3 * t ^ 2 - 3 * t + 1) :=
    hcop_t_quad.coprime_dvd_left (ht'_eq ▸ dvd_mul_left t' 12)
  obtain ⟨_, ⟨B, hB1, hB6⟩⟩ :=
    coprime_mul_eq_pow (r := 6) (by norm_num) ht'_pos ht_quad_pos hcop_t'_quad ht'_u6
  refine ⟨t, B, ht12, hB1, ?_⟩
  have hflt_id : (t - 1) ^ 3 + (3 * t ^ 2 - 3 * t + 1) = t ^ 3 := by
    zify [ht_pos, h3t_le]
    ring
  have hB23 : (B ^ 2) ^ 3 = B ^ 6 := by ring
  rw [hB23, ← hB6, hflt_id]

/-- **Lemma 35 (`no_cube_middle_div_three` — 100% Unconditional via `fermatLastTheoremThree`)**:
No integers `x ≥ 2` and `t_j ≥ 4` with `4 ∣ t_j` and `3 ∣ t_j` satisfy
`(x : ℤ) ^ 3 = chebT 3 t_j = t_j * (4 * t_j ^ 2 - 3)`. -/
theorem no_cube_middle_div_three {x t_j : ℤ}
    (hx : 2 ≤ x) (htj : 4 ≤ t_j) (h4 : (4 : ℤ) ∣ t_j) (h3 : (3 : ℤ) ∣ t_j) :
    x ^ 3 ≠ t_j * (4 * t_j ^ 2 - 3) := by
  intro heq
  set xn : ℕ := x.toNat
  set tn : ℕ := t_j.toNat
  have hxc : (xn : ℤ) = x := Int.toNat_of_nonneg (by linarith)
  have htc : (tn : ℤ) = t_j := Int.toNat_of_nonneg (by linarith)
  have hxn2 : 2 ≤ xn := by omega
  have htn4 : 4 ≤ tn := by omega
  have h4n : 4 ∣ tn := by omega
  have h3n : 3 ∣ tn := by omega
  have heq_nat : xn ^ 3 = tn * (4 * tn ^ 2 - 3) := by
    zify [show 3 ≤ 4 * tn ^ 2 by nlinarith]
    rw [hxc, htc]
    exact heq
  obtain ⟨t, B, ht12, hB1, hflt⟩ :=
    cube_middle_reduces_to_flt3 hxn2 htn4 h4n h3n heq_nat
  exact fermatLastTheoremThree (t - 1) (B ^ 2) t (by omega) (by positivity) (by omega) hflt

/-- Pell-Chebyshev formulation of Theorem 36: for any odd `j ≥ 1`, `d_1 ≥ 4` (`4 ∣ d_1`), and
`x ≥ 2`, if `(3 : ℤ) ∣ chebT j d_1`, then `(x : ℤ) ^ 3 ≠ chebT (3 * j) d_1`. -/
theorem cube_middle_div3_impossible {x d_1 : ℤ} {j : ℕ}
    (hx : 2 ≤ x) (hd1 : 4 ≤ d_1) (h4 : (4 : ℤ) ∣ d_1)
    (hj_odd : Odd j) (h3 : (3 : ℤ) ∣ chebT j d_1) :
    x ^ 3 ≠ chebT (3 * j) d_1 := by
  have hj1 : 1 ≤ j := by rcases hj_odd with ⟨t, rfl⟩; omega
  have ht_ge4 : 4 ≤ chebT j d_1 := by
    have hg := chebT_growth_lower_bound (by linarith : 2 ≤ d_1) hj1
    have hp : 1 ≤ (2 * d_1 - 1) ^ (j - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have h4t : (4 : ℤ) ∣ chebT j d_1 := h4.trans (dvd_chebT_of_odd hj_odd d_1)
  rw [chebT_mul, chebT_three]
  exact no_cube_middle_div_three hx ht_ge4 h4t h3

/-! ## 4. Theorems 39 and 40: Even-Exponent Descent & 54-Digit LTE Cascade on `n = 2 ^ a` -/

/-- One-step even-exponent descent on `n = 2 ^ (2 * c)`: rules out `c = 1` (`2 ^ 2 - 1 = 3` is not
powerful) and descends to `IsPowerfulTriple (2 ^ c)`. -/
theorem power_of_two_half_descent {c : ℕ} (hc1 : 1 ≤ c)
    (ht : IsPowerfulTriple (2 ^ (2 * c))) :
    2 ≤ c ∧ IsPowerfulTriple (2 ^ c) := by
  by_cases hc_eq1 : c = 1
  · exfalso
    subst hc_eq1
    have h3 : IsPowerful 3 := by simpa using ht.2.1
    have h9 : 3 ^ 2 ∣ 3 := h3.2 3 Nat.prime_three (dvd_refl 3)
    omega
  · have hc2 : 2 ≤ c := by omega
    have hm_pow : IsPowerful (2 ^ c) := isPowerful_pow (by norm_num) hc2
    have hsq : 2 ^ (2 * c) = (2 ^ c) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hsq] at ht
    obtain ⟨_, _, _, htc, _⟩ := squared_powerful_descent hm_pow ht
    exact ⟨hc2, htc⟩

/-- **Even-Exponent Descent (`power_of_two_even_descent`)**:
If `IsPowerfulTriple (2 ^ a)`, then `a` is NEVER a power of `2` (`∀ s, a ≠ 2 ^ s`), and writing
`a = 2 ^ s * u` with `Odd u`, we have `3 ≤ u` and `IsPowerfulTriple (2 ^ u)`. -/
theorem power_of_two_even_descent {a : ℕ} (ht : IsPowerfulTriple (2 ^ a)) :
    (∀ s : ℕ, a ≠ 2 ^ s) ∧
      ∃ s u : ℕ, Odd u ∧ 3 ≤ u ∧ a = 2 ^ s * u ∧ IsPowerfulTriple (2 ^ u) := by
  obtain ⟨_, h4_le, _, _, _⟩ := powerfulTriple_basic ht
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at h4_le
  obtain ⟨s, u, hu_odd, hu1, ha_eq⟩ := exists_two_pow_mul_odd_pos (by omega : 1 ≤ a)
  have hdesc : ∀ t : ℕ, IsPowerfulTriple (2 ^ (2 ^ t * u)) →
      3 ≤ u ∧ IsPowerfulTriple (2 ^ u) := by
    intro t
    induction t with
    | zero =>
      intro ht0
      simp only [pow_zero, one_mul] at ht0
      have hu_ne1 : u ≠ 1 := by
        rintro rfl
        have h2 : 2 ≤ 2 ^ 1 := ht0.1
        have h3 : IsPowerful 3 := by simpa using ht0.2.2.2
        have h9 : 3 ^ 2 ∣ 3 := h3.2 3 Nat.prime_three (dvd_refl 3)
        omega
      exact ⟨by rcases hu_odd with ⟨k, rfl⟩; omega, ht0⟩
    | succ t' ih =>
      intro htt
      have hrew : 2 ^ (t' + 1) * u = 2 * (2 ^ t' * u) := by rw [pow_succ']; ring
      rw [hrew] at htt
      have hc1 : 1 ≤ 2 ^ t' * u :=
        Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hu1
      obtain ⟨_, ht'⟩ := power_of_two_half_descent hc1 htt
      exact ih ht'
  obtain ⟨hu3, htu⟩ := hdesc s (ha_eq ▸ ht)
  refine ⟨fun r hr => ?_, s, u, hu_odd, hu3, ha_eq, htu⟩
  have hdiv_odd : u ∣ 2 ^ r := ⟨2 ^ s, by rw [← hr, ha_eq, mul_comm]⟩
  have hcop : Nat.Coprime u (2 ^ r) := (Nat.coprime_two_right.mpr hu_odd).pow_right r
  have hu_eq1 : u = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdiv_odd))
  omega

/-- Elementary first-order binomial expansion modulo `q ^ 2` in `ℤ`:
`(y + k * q) ^ (n + 1) ≡ y ^ (n + 1) + (n + 1) * y ^ n * k * q (mod q ^ 2)`. -/
theorem int_pow_linear_mod_sq (y k q : ℤ) (n : ℕ) :
    ∃ t : ℤ, (y + k * q) ^ (n + 1) =
      y ^ (n + 1) + ((n + 1 : ℕ) : ℤ) * y ^ n * (k * q) + t * q ^ 2 := by
  induction n with
  | zero =>
    exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨((m + 1 : ℕ) : ℤ) * y ^ m * k ^ 2 + t * y + t * k * q, ?_⟩
    rw [pow_succ (y + k * q) (m + 1), ht]
    push_cast
    ring

/-- **Self-Contained Lifting-the-Exponent (`LTE`) Step (`lte_powerful_step`)**:
Let `u` be odd, `d ∣ u` (`1 ≤ d`), and `q ≥ 3` be an odd prime. If `IsPowerfulTriple (2 ^ u)` and
either `(2 ^ d - 1) % q = 0 ∧ (2 ^ d - 1) % (q ^ 2) ≠ 0` or
`(2 ^ d + 1) % q = 0 ∧ (2 ^ d + 1) % (q ^ 2) ≠ 0`, then `q ∣ u`. -/
theorem lte_powerful_step {u d q : ℕ}
    (hu_odd : Odd u) (hd_pos : 1 ≤ d) (hd_dvd : d ∣ u)
    (hq : Nat.Prime q) (_hq3 : 3 ≤ q) (ht : IsPowerfulTriple (2 ^ u))
    (hwit : ((2 ^ d - 1) % q = 0 ∧ (2 ^ d - 1) % (q ^ 2) ≠ 0) ∨
            ((2 ^ d + 1) % q = 0 ∧ (2 ^ d + 1) % (q ^ 2) ≠ 0)) :
    q ∣ u := by
  set m := u / d
  have hu_eq : u = d * m := (Nat.mul_div_cancel' hd_dvd).symm
  have hm_odd : Odd m := hu_odd.of_dvd_nat ⟨d, by rw [hu_eq, mul_comm]⟩
  rcases hm_odd with ⟨r, hr⟩
  have hm_succ : m = 2 * r + 1 := hr
  have h2d_ge2 : 2 ≤ 2 ^ d := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_pos
  rcases hwit with ⟨hmod1, hmod2⟩ | ⟨hmod1, hmod2⟩
  · -- Minus branch: q ∣ 2^d - 1, q^2 ∤ 2^d - 1
    have hq_dvd_d : q ∣ 2 ^ d - 1 := Nat.dvd_of_mod_eq_zero hmod1
    rcases hq_dvd_d with ⟨k_nat, hk_nat⟩
    have hq_not_k : ¬ q ∣ k_nat := by
      rintro ⟨c, rfl⟩
      apply hmod2
      have : q ^ 2 ∣ 2 ^ d - 1 := ⟨c, by rw [hk_nat]; ring⟩
      exact Nat.mod_eq_zero_of_dvd this
    have h2d_int : (2 : ℤ) ^ d = 1 + (k_nat : ℤ) * (q : ℤ) := by
      have : ((2 ^ d - 1 : ℕ) : ℤ) = (q : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ d)] at this
      push_cast at this
      linarith
    obtain ⟨t, ht_exp⟩ := int_pow_linear_mod_sq 1 (k_nat : ℤ) (q : ℤ) (2 * r)
    have h2u_int : ((2 ^ u - 1 : ℕ) : ℤ) =
        (m : ℤ) * (k_nat : ℤ) * (q : ℤ) + t * (q : ℤ) ^ 2 := by
      have h1 : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by norm_num)
      rw [Nat.cast_sub h1]
      push_cast
      have hpow : (2 : ℤ) ^ u = ((2 : ℤ) ^ d) ^ (2 * r + 1) := by
        rw [hu_eq, hm_succ, pow_mul]
      rw [hpow, h2d_int, ht_exp, hm_succ]
      push_cast; ring
    have hq_dvd_2u : q ∣ 2 ^ u - 1 := by
      have hq_int : (q : ℤ) ∣ ((2 ^ u - 1 : ℕ) : ℤ) :=
        ⟨(m : ℤ) * (k_nat : ℤ) + t * (q : ℤ), by rw [h2u_int]; ring⟩
      exact Int.ofNat_dvd.mp hq_int
    have hq2_dvd_2u : q ^ 2 ∣ 2 ^ u - 1 := ht.2.1.2 q hq hq_dvd_2u
    have hq2_int : (q : ℤ) ^ 2 ∣ ((2 ^ u - 1 : ℕ) : ℤ) := by
      simpa using Int.ofNat_dvd.mpr hq2_dvd_2u
    rw [h2u_int] at hq2_int
    have hq2_mk : (q : ℤ) ^ 2 ∣ (m : ℤ) * (k_nat : ℤ) * (q : ℤ) := by
      rcases hq2_int with ⟨s, hs⟩
      exact ⟨s - t, by linarith⟩
    rcases hq2_mk with ⟨c, hc⟩
    have hq_mk_int : (q : ℤ) ∣ (m : ℤ) * (k_nat : ℤ) := by
      refine ⟨c, ?_⟩
      have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      apply mul_right_cancel₀ hq0
      linarith
    have hq_mk : q ∣ m * k_nat := Int.ofNat_dvd.mp (by simpa using hq_mk_int)
    have hq_m : q ∣ m := (hq.dvd_mul.mp hq_mk).resolve_right hq_not_k
    exact hq_m.trans ⟨d, by rw [hu_eq, mul_comm]⟩
  · -- Plus branch: q ∣ 2^d + 1, q^2 ∤ 2^d + 1
    have hq_dvd_d : q ∣ 2 ^ d + 1 := Nat.dvd_of_mod_eq_zero hmod1
    rcases hq_dvd_d with ⟨k_nat, hk_nat⟩
    have hq_not_k : ¬ q ∣ k_nat := by
      rintro ⟨c, rfl⟩
      apply hmod2
      have : q ^ 2 ∣ 2 ^ d + 1 := ⟨c, by rw [hk_nat]; ring⟩
      exact Nat.mod_eq_zero_of_dvd this
    have h2d_int : (2 : ℤ) ^ d = -1 + (k_nat : ℤ) * (q : ℤ) := by
      have : ((2 ^ d + 1 : ℕ) : ℤ) = (q : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
      push_cast at this
      linarith
    obtain ⟨t, ht_exp⟩ := int_pow_linear_mod_sq (-1) (k_nat : ℤ) (q : ℤ) (2 * r)
    have hneg1_even : (-1 : ℤ) ^ (2 * r) = 1 := by
      rw [pow_mul]; norm_num
    have hneg1_odd : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, hneg1_even]; norm_num
    have h2u_int : ((2 ^ u + 1 : ℕ) : ℤ) =
        (m : ℤ) * (k_nat : ℤ) * (q : ℤ) + t * (q : ℤ) ^ 2 := by
      push_cast
      have hpow : (2 : ℤ) ^ u = ((2 : ℤ) ^ d) ^ (2 * r + 1) := by
        rw [hu_eq, hm_succ, pow_mul]
      rw [hpow, h2d_int, ht_exp, hneg1_odd, hneg1_even, hm_succ]
      push_cast; ring
    have hq_dvd_2u : q ∣ 2 ^ u + 1 := by
      have hq_int : (q : ℤ) ∣ ((2 ^ u + 1 : ℕ) : ℤ) :=
        ⟨(m : ℤ) * (k_nat : ℤ) + t * (q : ℤ), by rw [h2u_int]; ring⟩
      exact Int.ofNat_dvd.mp hq_int
    have hq2_dvd_2u : q ^ 2 ∣ 2 ^ u + 1 := ht.2.2.2.2 q hq hq_dvd_2u
    have hq2_int : (q : ℤ) ^ 2 ∣ ((2 ^ u + 1 : ℕ) : ℤ) := by
      simpa using Int.ofNat_dvd.mpr hq2_dvd_2u
    rw [h2u_int] at hq2_int
    have hq2_mk : (q : ℤ) ^ 2 ∣ (m : ℤ) * (k_nat : ℤ) * (q : ℤ) := by
      rcases hq2_int with ⟨s, hs⟩
      exact ⟨s - t, by linarith⟩
    rcases hq2_mk with ⟨c, hc⟩
    have hq_mk_int : (q : ℤ) ∣ (m : ℤ) * (k_nat : ℤ) := by
      refine ⟨c, ?_⟩
      have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      apply mul_right_cancel₀ hq0
      linarith
    have hq_mk : q ∣ m * k_nat := Int.ofNat_dvd.mp (by simpa using hq_mk_int)
    have hq_m : q ∣ m := (hq.dvd_mul.mp hq_mk).resolve_right hq_not_k
    exact hq_m.trans ⟨d, by rw [hu_eq, mul_comm]⟩

/-! ### Fast Pure-Kernel `powMod` and Odd Trial-Division Primality Validator -/

/-- Tail-recursive binary modular exponentiation on `ℕ` (reduces in milliseconds via `decide`). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | k + 1, acc, base, exp, m =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      powModAux k acc' ((base * base) % m) (exp / 2) m

/-- Fast modular exponentiation with explicit step fuel (`e < 2 ^ fuel`). -/
def powModFuel (fuel a e m : ℕ) : ℕ :=
  powModAux fuel (1 % m) (a % m) e m

/-- Loop invariant for `powModAux`. -/
theorem powModAux_eq : ∀ (k acc base exp m : ℕ), exp < 2 ^ k →
    powModAux k (acc % m) base exp m = (acc * base ^ exp) % m
  | 0, acc, base, exp, m, hexp => by
    have h0 : exp = 0 := by simpa using hexp
    subst h0; simp [powModAux]
  | k + 1, acc, base, exp, m, hexp => by
    unfold powModAux
    split_ifs with h0 hodd
    · subst h0; simp
    · have hdiv : exp / 2 < 2 ^ k := by rw [pow_succ'] at hexp; omega
      have hacc : (acc % m * base) % m = (acc * base) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hacc, powModAux_eq k (acc * base) ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
      congr 1
      calc
        acc * base * (base * base) ^ (exp / 2)
            = acc * base * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [pow_succ]; ring
        _ = acc * base ^ exp := by rw [← hexp_eq]
    · have hdiv : exp / 2 < 2 ^ k := by rw [pow_succ'] at hexp; omega
      rw [powModAux_eq k acc ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) := by omega
      congr 1
      calc
        acc * (base * base) ^ (exp / 2)
            = acc * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * base ^ exp := by rw [← hexp_eq]

/-- Exact soundness of `powModFuel`: `powModFuel fuel a e m = a ^ e % m` when `e < 2 ^ fuel`. -/
theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  unfold powModFuel
  rw [powModAux_eq fuel 1 (a % m) e m he, one_mul, ← Nat.pow_mod]

/-- Odd trial-divisor loop checking `q % f ≠ 0` for `f = cur, cur + 2, ..., cur + 2 * (steps - 1)`
with `f < q`. -/
def oddNoDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, cur, q => ((q ≤ cur) || (q % cur != 0)) && oddNoDivAux steps (cur + 2) q

/-- If `oddNoDivAux` returns true and `cur` is odd, no odd `f < q` in `[cur, cur + 2 * steps)` divides `q`. -/
theorem oddNoDivAux_sound : ∀ (steps cur q f : ℕ),
    oddNoDivAux steps cur q = true → Odd cur → Odd f → cur ≤ f → f < cur + 2 * steps → f < q →
    ¬ f ∣ q
  | 0, cur, _, f, _, _, _, hge, hlt, _ => by omega
  | steps + 1, cur, q, f, hok, hcur_odd, hf_odd, hge, hlt, hf_lt_q => by
    simp only [oddNoDivAux, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hok
    rcases hok with ⟨hcur_ok, hrest⟩
    by_cases heq : f = cur
    · subst heq
      rcases hcur_ok with hle | hmod
      · omega
      · intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
    · have hcur2 : cur + 2 ≤ f := by
        rcases hcur_odd with ⟨a, rfl⟩
        rcases hf_odd with ⟨b, rfl⟩
        omega
      have hcur2_odd : Odd (cur + 2) := by
        rcases hcur_odd with ⟨a, rfl⟩
        exact ⟨a + 1, by ring⟩
      exact oddNoDivAux_sound steps (cur + 2) q f hrest hcur2_odd hf_odd hcur2 (by omega) hf_lt_q

/-- Two-level stack-shallow odd trial-divisor loop (`blocks` chunks of `32` odd divisors, so
recursion depth never exceeds `max(blocks, 32)` inside kernel `decide`). -/
def oddNoDiv2D : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | blocks + 1, cur, q => oddNoDivAux 32 cur q && oddNoDiv2D blocks (cur + 64) q

/-- If `oddNoDiv2D` returns true and `cur` is odd, no odd `f < q` in `[cur, cur + 64 * blocks)` divides `q`. -/
theorem oddNoDiv2D_sound : ∀ (blocks cur q f : ℕ),
    oddNoDiv2D blocks cur q = true → Odd cur → Odd f → cur ≤ f → f < cur + 64 * blocks → f < q →
    ¬ f ∣ q
  | 0, cur, _, f, _, _, _, hge, hlt, _ => by omega
  | blocks + 1, cur, q, f, hok, hcur_odd, hf_odd, hge, hlt, hf_lt_q => by
    simp only [oddNoDiv2D, Bool.and_eq_true] at hok
    by_cases hfirst : f < cur + 64
    · exact oddNoDivAux_sound 32 cur q f hok.1 hcur_odd hf_odd hge (by omega) hf_lt_q
    · have hcur64_odd : Odd (cur + 64) := by
        rcases hcur_odd with ⟨a, rfl⟩
        exact ⟨a + 32, by ring⟩
      exact oddNoDiv2D_sound blocks (cur + 64) q f hok.2 hcur64_odd hf_odd
        (by omega) (by omega) hf_lt_q

/-- Fast deterministic odd-primality certificate with `blocks` chunks of `32` odd divisors
(`q < (3 + 64 * blocks) ^ 2`, special-casing `q = 3`). -/
def checkOddPrime (q blocks : ℕ) : Bool :=
  if q == 3 then true
  else (5 ≤ q) && (q % 2 == 1) && (q < (3 + 64 * blocks) ^ 2) && oddNoDiv2D blocks 3 q

/-- Soundness of `checkOddPrime`: `checkOddPrime q blocks = true` implies `Nat.Prime q ∧ 3 ≤ q`. -/
theorem prime_of_checkOddPrime {q blocks : ℕ} (hok : checkOddPrime q blocks = true) :
    Nat.Prime q ∧ 3 ≤ q := by
  unfold checkOddPrime at hok
  by_cases hq3_eq : q = 3
  · subst hq3_eq
    exact ⟨Nat.prime_three, le_refl 3⟩
  · have hbeq : (q == 3) = false := beq_false_of_ne hq3_eq
    rw [hbeq] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hq5, hq_odd⟩, hq_lt⟩, hnodiv⟩
    refine ⟨?_, by omega⟩
    by_contra hnot_p
    set f := q.minFac
    have hf_prime : Nat.Prime f := Nat.minFac_prime (by omega)
    have hf_dvd : f ∣ q := Nat.minFac_dvd q
    have hf_sq : f ^ 2 ≤ q := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < q) hnot_p
    have hf_lt : f < 3 + 64 * blocks := by nlinarith
    have hf_ne2 : f ≠ 2 := by
      intro hf2
      rcases hf_dvd with ⟨k, hk⟩
      rw [hf2] at hk
      omega
    have hf_ge3 : 3 ≤ f := by
      have := hf_prime.two_le; omega
    have hf_lt_q : f < q := by nlinarith
    have hf_odd : Odd f := hf_prime.odd_of_ne_two hf_ne2
    exact oddNoDiv2D_sound blocks 3 q f hnodiv ⟨1, by norm_num⟩ hf_odd hf_ge3 hf_lt hf_lt_q hf_dvd

/-- Single-step validator for the Base-2 LTE prime-divisor cascade:
`(d, isPlus, q, steps)` checks `1 ≤ d ≤ 500`, `d ∣ accProd`, `¬ (q ∣ accProd)`,
`checkOddPrime q steps`, and `v_q(2^d ± 1) = 1` via 10-step `powModFuel`. -/
def checkCascadeStep (accProd : ℕ) (step : ℕ × Bool × ℕ × ℕ) : Bool :=
  let (d, isPlus, q, steps) := step
  (1 ≤ d) && (d ≤ 500) && (accProd % d == 0) && (accProd % q != 0) &&
    checkOddPrime q steps &&
    if isPlus then
      (powModFuel 10 2 d q == q - 1) && (powModFuel 10 2 d (q ^ 2) != q ^ 2 - 1)
    else
      (powModFuel 10 2 d q == 1) && (powModFuel 10 2 d (q ^ 2) != 1)

/-- Sequential validator for a list of Base-2 LTE cascade steps starting from `accProd`. -/
def checkCascadeList : ℕ → List (ℕ × Bool × ℕ × ℕ) → Bool
  | _, [] => true
  | accProd, step :: rest =>
    checkCascadeStep accProd step && checkCascadeList (accProd * step.2.2.1) rest

/-- Final divisor product accumulated along `steps`. -/
def cascadeFinalProd : ℕ → List (ℕ × Bool × ℕ × ℕ) → ℕ
  | accProd, [] => accProd
  | accProd, step :: rest => cascadeFinalProd (accProd * step.2.2.1) rest

/-- Soundness of a single `checkCascadeStep`: if `accProd ∣ u` (`Odd u`, `IsPowerfulTriple (2 ^ u)`),
then `accProd * q ∣ u`. -/
theorem checkCascadeStep_sound {u accProd : ℕ} {step : ℕ × Bool × ℕ × ℕ}
    (hu_odd : Odd u) (ht : IsPowerfulTriple (2 ^ u))
    (hacc : accProd ∣ u) (hok : checkCascadeStep accProd step = true) :
    accProd * step.2.2.1 ∣ u := by
  rcases step with ⟨d, isPlus, q, steps⟩
  simp only [checkCascadeStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hd1, hd500⟩, hd_acc⟩, hq_not_acc⟩, hprime_ok⟩, hwit_bool⟩
  obtain ⟨hq_prime, hq3⟩ := prime_of_checkOddPrime hprime_ok
  have hd_dvd_u : d ∣ u := (Nat.dvd_of_mod_eq_zero hd_acc).trans hacc
  have hd_lt : d < 2 ^ 10 := by omega
  have h2d_ge2 : 2 ≤ 2 ^ d := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
  have hq2_ge9 : 9 ≤ q ^ 2 := by nlinarith
  have hq_u : q ∣ u := by
    cases isPlus
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq] at hwit_bool
      rcases hwit_bool with ⟨hm_q, hm_q2⟩
      rw [powModFuel_eq 10 2 d q hd_lt] at hm_q
      rw [powModFuel_eq 10 2 d (q ^ 2) hd_lt] at hm_q2
      have hdiv_q : (2 ^ d - 1) % q = 0 := by
        have h1 : (2 ^ d - 1 + 1) % q = 1 % q := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ d), hm_q, Nat.mod_eq_of_lt (by omega : 1 < q)]
        have hrem_lt : (2 ^ d - 1) % q < q := Nat.mod_lt _ (by omega)
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
        by_cases hz : (2 ^ d - 1) % q = 0
        · exact hz
        · have : (2 ^ d - 1) % q + 1 < q ∨ (2 ^ d - 1) % q + 1 = q := by omega
          rcases this with hlt | heq
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [heq, Nat.mod_self] at h1; omega
      have hndiv_q2 : (2 ^ d - 1) % (q ^ 2) ≠ 0 := by
        intro hz2
        apply hm_q2
        rcases Nat.dvd_of_mod_eq_zero hz2 with ⟨c, hc⟩
        have h2d_eq : 2 ^ d = q ^ 2 * c + 1 := by omega
        rw [h2d_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q ^ 2)]
      exact lte_powerful_step hu_odd hd1 hd_dvd_u hq_prime hq3 ht (Or.inl ⟨hdiv_q, hndiv_q2⟩)
    · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hwit_bool
      rcases hwit_bool with ⟨hm_q, hm_q2⟩
      rw [powModFuel_eq 10 2 d q hd_lt] at hm_q
      rw [powModFuel_eq 10 2 d (q ^ 2) hd_lt] at hm_q2
      have hdiv_q : (2 ^ d + 1) % q = 0 := by
        rw [← Nat.mod_add_mod, hm_q, show q - 1 + 1 = q by omega, Nat.mod_self]
      have hndiv_q2 : (2 ^ d + 1) % (q ^ 2) ≠ 0 := by
        intro hz2
        apply hm_q2
        set Q2 := q ^ 2
        have hQ2_ge9 : 9 ≤ Q2 := hq2_ge9
        have hrem_lt : 2 ^ d % Q2 < Q2 := Nat.mod_lt _ (by omega)
        rw [← Nat.mod_add_mod] at hz2
        have : 2 ^ d % Q2 + 1 < Q2 ∨ 2 ^ d % Q2 + 1 = Q2 := by omega
        rcases this with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hz2; omega
        · omega
      exact lte_powerful_step hu_odd hd1 hd_dvd_u hq_prime hq3 ht (Or.inr ⟨hdiv_q, hndiv_q2⟩)
  have hcop : Nat.Coprime accProd q :=
    (hq_prime.coprime_iff_not_dvd.mpr fun hqa => hq_not_acc (Nat.mod_eq_zero_of_dvd hqa)).symm
  exact hcop.mul_dvd_of_dvd_of_dvd hacc hq_u

/-- Sequential soundness of `checkCascadeList`: `cascadeFinalProd accProd steps ∣ u`. -/
theorem checkCascadeList_sound {u : ℕ} (hu_odd : Odd u) (ht : IsPowerfulTriple (2 ^ u)) :
    ∀ (steps : List (ℕ × Bool × ℕ × ℕ)) (accProd : ℕ),
      accProd ∣ u → checkCascadeList accProd steps = true →
      cascadeFinalProd accProd steps ∣ u
  | [], accProd, hacc, _ => hacc
  | step :: rest, accProd, hacc, hok => by
    simp only [checkCascadeList, Bool.and_eq_true] at hok
    exact checkCascadeList_sound hu_odd ht rest (accProd * step.2.2.1)
      (checkCascadeStep_sound hu_odd ht hacc hok.1) hok.2

/-- The 17 forced prime steps `(d, isPlus, q, oddTrialBlocks)` of the forced-prime cascade. -/
def base2CascadeSteps : List (ℕ × Bool × ℕ × ℕ) :=
  [ (1, true, 3, 0)
  , (3, false, 7, 1)
  , (7, false, 127, 1)
  , (7, true, 43, 1)
  , (21, false, 337, 1)
  , (21, true, 5419, 3)
  , (43, false, 431, 1)
  , (43, false, 9719, 3)
  , (43, false, 2099863, 23)
  , (129, true, 1033, 1)
  , (337, false, 18199, 3)
  , (337, true, 21569, 3)
  , (381, false, 2287, 1)
  , (381, false, 15241, 3)
  , (381, true, 3049, 1)
  , (431, false, 863, 1)
  , (431, false, 3449, 1) ]

/-- Ordered list of the 17 prime divisors of `a` forced here by `IsPowerfulTriple (2 ^ a)`. -/
def base2ForcedPrimes : List ℕ :=
  [3, 7, 43, 127, 337, 431, 863, 1033, 2287, 3049, 3449, 5419, 9719, 15241, 18199, 21569, 2099863]

/-- Exact 54-digit forced divisor `L_div` of `a` from the 17-prime cascade. -/
def base2ForcedDivisor : ℕ :=
  236292118378493202900985395194819406113736590850368283

/-- In-kernel verification (`by decide`, zero `native_decide`) of all 17 LTE cascade steps. -/
theorem checkCascadeList_base2_true :
    checkCascadeList 1 base2CascadeSteps = true := by
  decide

/-- In-kernel verification that `cascadeFinalProd 1 base2CascadeSteps` equals both
`base2ForcedPrimes.prod` and the 54-digit integer `base2ForcedDivisor`. -/
theorem base2ForcedDivisor_eq_prod :
    cascadeFinalProd 1 base2CascadeSteps = base2ForcedDivisor ∧
      base2ForcedPrimes.prod = base2ForcedDivisor := by
  decide

/-- **Theorem 39 (`power_of_two_forced_54_digit_divisor` — 100% Unconditional)**:
If `(2 ^ a - 1, 2 ^ a, 2 ^ a + 1)` is a powerful triple, then
`236292118378493202900985395194819406113736590850368283 ∣ a`. -/
theorem power_of_two_forced_54_digit_divisor {a : ℕ} (ht : IsPowerfulTriple (2 ^ a)) :
    236292118378493202900985395194819406113736590850368283 ∣ a := by
  obtain ⟨_, s, u, hu_odd, _, ha_eq, htu⟩ := power_of_two_even_descent ht
  have hdvd_u : cascadeFinalProd 1 base2CascadeSteps ∣ u :=
    checkCascadeList_sound hu_odd htu base2CascadeSteps 1 (one_dvd u) checkCascadeList_base2_true
  rw [base2ForcedDivisor_eq_prod.1] at hdvd_u
  exact hdvd_u.trans ⟨2 ^ s, by rw [ha_eq, mul_comm]⟩

/-- **Theorem 40 (`power_of_two_middle_gt_10_pow_7e52` — 100% Unconditional)**:
Every power-of-2 powerful triple `(2 ^ a - 1, 2 ^ a, 2 ^ a + 1)` satisfies both
`236292118378493202900985395194819406113736590850368283 ∣ a` and
`10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10)) < 2 ^ a`
(improving Sayim's Oct 2026 `a ≤ 100,000` Open Problem C bound by 48 orders of magnitude). -/
theorem power_of_two_middle_gt_10_pow_7e52 {a : ℕ} (ht : IsPowerfulTriple (2 ^ a)) :
    236292118378493202900985395194819406113736590850368283 ∣ a ∧
      10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10)) < 2 ^ a := by
  have hdvd := power_of_two_forced_54_digit_divisor ht
  set L := 236292118378493202900985395194819406113736590850368283
  have ha_pos : 1 ≤ a := by
    obtain ⟨_, h4, _, _, _⟩ := powerfulTriple_basic ht
    by_contra h0
    have : a = 0 := Nat.eq_zero_of_not_pos h0
    subst this; norm_num at h4
  have hL_le_a : L ≤ a := Nat.le_of_dvd ha_pos hdvd
  set q := L / 10
  have hq_pos : 1 ≤ q := by decide
  have h10q_le_a : 10 * q ≤ a := by omega
  have hpow_lt : (10 ^ 3) ^ q < (2 ^ 10) ^ q :=
    Nat.pow_lt_pow_left (by norm_num : 10 ^ 3 < 2 ^ 10) (by omega : q ≠ 0)
  have hlt_2a : 10 ^ (3 * q) < 2 ^ a := by
    calc
      10 ^ (3 * q) = (10 ^ 3) ^ q := pow_mul 10 3 q
      _ < (2 ^ 10) ^ q := hpow_lt
      _ = 2 ^ (10 * q) := (pow_mul 2 10 q).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h10q_le_a
  exact ⟨hdvd, hlt_2a⟩

/-! ## 5. Non-Existence Formulations of the Power-of-Two Exclusions -/

/-- No integer of the form `2 ^ (2 ^ s)` is the middle of a powerful triple. -/
theorem no_power_of_two_two_pow_exp (s : ℕ) :
    ¬ IsPowerfulTriple (2 ^ (2 ^ s)) :=
  fun ht => (power_of_two_even_descent ht).1 s rfl

/-- Even-exponent descent in non-existence form: for any `s : ℕ` and odd `u : ℕ`, if `u < 3` or
`2 ^ u` is not the middle of a powerful triple, then `2 ^ (2 ^ s * u)` is not the middle of a
powerful triple. -/
theorem no_power_of_two_even_descent {s u : ℕ} (hu_odd : Odd u)
    (hno : ¬ (3 ≤ u ∧ IsPowerfulTriple (2 ^ u))) :
    ¬ IsPowerfulTriple (2 ^ (2 ^ s * u)) := by
  intro ht
  obtain ⟨_, s', u', hu'_odd, hu'3, heq, htu'⟩ := power_of_two_even_descent ht
  have hu_dvd_u' : u ∣ u' :=
    ((Nat.coprime_two_right.mpr hu_odd).pow_right s').dvd_of_dvd_mul_left
      ⟨2 ^ s, by rw [← heq, mul_comm]⟩
  have hu'_dvd_u : u' ∣ u :=
    ((Nat.coprime_two_right.mpr hu'_odd).pow_right s).dvd_of_dvd_mul_left
      ⟨2 ^ s', by rw [heq, mul_comm]⟩
  have hu_eq : u = u' := Nat.dvd_antisymm hu_dvd_u' hu'_dvd_u
  subst hu_eq
  exact hno ⟨hu'3, htu'⟩

/-- No power of two `2 ^ a` whose exponent `a` is not divisible by the 54-digit forced product
`236292118378493202900985395194819406113736590850368283` is the middle of a powerful triple. -/
theorem no_power_of_two_powerfulTriple_not_dvd_54_digit {a : ℕ}
    (hndvd : ¬ (236292118378493202900985395194819406113736590850368283 ∣ a)) :
    ¬ IsPowerfulTriple (2 ^ a) :=
  fun ht => hndvd (power_of_two_forced_54_digit_divisor ht)

/-- No power of two `2 ^ a ≤ 10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10))`
is the middle of a powerful triple (improving Sayim 2026 by 48 orders of magnitude on `a`). -/
theorem no_power_of_two_powerfulTriple_le_10_pow_7e52 {a : ℕ}
    (hle : 2 ^ a ≤ 10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10))) :
    ¬ IsPowerfulTriple (2 ^ a) :=
  fun ht => absurd (power_of_two_middle_gt_10_pow_7e52 ht).2 (not_lt.mpr hle)

end ErdosMollinWalsh

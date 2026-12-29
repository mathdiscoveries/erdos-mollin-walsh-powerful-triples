/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosMollinWalsh.ChebyshevAndPowerOfTwo
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic

public import Mathlib.Tactic.Positivity

/-!
# Pell Wing-1 Bounds, Two-Wing `10^6` Sieve, Integer-Power ABC Cutoffs, & Hensel Stabilization

Formalizes Pell Wing-1 bounds, the unconditional in-kernel two-wing `10^6` scan,
integer-power ABC radical cutoffs, and all-`k` local Hensel stabilization for Erdős Problem #364.
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

1. **Chebyshev Rank Amplification, Wing-1 Kills, Analytic `d > 250,000` Bound, & `10^6` Sieve**:
   - Multi-witness Chebyshev rank amplification (`chebT_rank_amplification`): for odd `k₀ ≥ 1`,
     odd `m ≥ 1`, and odd prime `q`, `(chebT k₀ x) % q = 0 ∧ (chebT k₀ x) % (q ^ 2) ≠ 0` and
     `(chebT (k₀ * m) x) % (q ^ 2) = 0` force `(q : ℤ) ∣ m`.
   - Exact Pell Wing-1 `T_1` inequalities (`pell_wing1_t1_sq_bounds`) and analytic `d > 250,000`
     bound (`wing1_analytic_gt_250000`: `(10 : ℤ) ^ 23 < chebT d' T_1`).
   - Unconditional in-kernel refutations of the admissible small Wing-1 lattice points
     `(d, k) = (7, 7)` (`n = 130576328`), `(d, k) = (15, 15)` (`n = 13837575261124`), and
     `(d, k) = (7, 21)` (`n = 8905398244301708746029224`).
   - Exact in-kernel `B^3` (`101^3 > 10^6 + 1`) two-wing scan of `a^2 * b^3` covering all canonical pairs and allowing nonsquarefree `b`
     (`no_powerfulTriple_le_million : ∀ n ≤ 10 ^ 6, ¬ IsPowerfulTriple n`), yielding
     `fourth_power_middle_gt_trillion : IsPowerfulTriple (z ^ 4) → 10 ^ 12 < z ^ 4`.
2. **Integer-Power ABC Cutoffs & Reyssat Comparisons**:
   - Radical `rad m := m.primeFactors.prod id` satisfying `rad m ^ 2 * b ≤ m` whenever
     `m = a ^ 2 * b ^ 3` (`1 ≤ a, b`).
   - Global radical slack for `IsPowerfulTriple n` (`abc_global_radical_slack`): `196 * rad (n * (n ^ 2 - 1)) ^ 4 < n ^ 6`.
   - Unit cofactor exclusion (`even_sq_sub_one_ne_cube`): `2 ≤ n → Even n → n ^ 2 - 1 ≠ d ^ 3`.
   - Restricted-radical cofactor regime for `IsPowerfulTriple n` and `d, m ≥ 1` (`abc_restricted_radical_beats_reyssat`): when
     `radPrimeToD m d ^ 3 ≤ m ^ 2` (`n ^ 2 - 1 = d ^ 3 * m ^ 2`, `Squarefree d`),
     `rad (n * (n ^ 2 - 1)) ^ 12 < n ^ 14`, while Reyssat's record `(2, 3^10 * 109, 23^5)` satisfies
     `(23 ^ 5) ^ 7 < 15042 ^ 12`.
   - Both-wing `m`-th power middle cutoffs (`abc_mth_power_middle_cutoff`,
     `abc_fifth_power_middle_beats_reyssat`): for `IsPowerfulTriple (z ^ m)` (`1 ≤ m`),
     `7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m) < (z ^ (2 * m)) ^ (m + 1)`, and for every
     `m ≥ 5`, `rad ^ 5 < C ^ 3` while Reyssat satisfies `(23 ^ 5) ^ 3 < 15042 ^ 5`.
3. **Local Hensel Stabilization at `p ^ 2` & CRT Sieve Densities**:
   - Exact mod-`p^k` (prime `p`, `k ≥ 2`) locally admissible residue finset `localAdmissible p k` proved
     equivalent to existence of a positive integer lift avoiding `v_p = 1` on `(N - 1, N, N + 1)`.
   - Unconditional all-`k ≥ 2` counts `(localAdmissible 2 k).card = 2 ^ (k - 2)` and
     `(localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ (k - 2)` (`3 ≤ p ^ 2 - 3 * p + 3`)
     for every odd prime `p ≥ 3` (**complete Hensel stabilization at `p^2`**), exact rational
     CRT density milestones `δ(3) = 1/12`, `δ(5) = 13/300`, `δ(7) = 403/14700`, and the pure
     `Finset` prime-product bound `sieve_density_997_finset` (`⌊1 / δ(997)⌋ = 818`, `δ(997) < 1 / 800`).
-/

@[expose] public section

namespace ErdosMollinWalsh

open scoped BigOperators

/-! ## 1. Lemma 41, Wing-1 Lattice Refutations, Analytic `d > 250,000` Bound, & `10^6` Sieve -/

/-- Simultaneous modulo-`y^2` / modulo-`y^3` Taylor expansion of `chebT (2 * r) y` and
`chebT (2 * r + 1) y` proved by 1-step induction without binomial sums. -/
theorem chebT_even_odd_mod_cube (r : ℕ) (y : ℤ) :
    (∃ a : ℤ, chebT (2 * r) y = (-1 : ℤ) ^ r + a * y ^ 2) ∧
      (∃ b : ℤ, chebT (2 * r + 1) y = (-1 : ℤ) ^ r * ((2 * r + 1 : ℕ) : ℤ) * y + b * y ^ 3) := by
  induction r with
  | zero =>
    exact ⟨⟨0, by simp [chebT]⟩, ⟨0, by simp [chebT]⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h_even : chebT (2 * (n + 1)) y =
        (-1 : ℤ) ^ (n + 1) +
          (2 * (-1 : ℤ) ^ n * ((2 * n + 1 : ℕ) : ℤ) + 2 * b * y ^ 2 - a) * y ^ 2 := by
      have hrec : chebT (2 * (n + 1)) y = 2 * y * chebT (2 * n + 1) y - chebT (2 * n) y := by
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx]; rfl
      rw [hrec, hb, ha, pow_succ]
      ring
    refine ⟨⟨_, h_even⟩, ?_⟩
    set a' := 2 * (-1 : ℤ) ^ n * ((2 * n + 1 : ℕ) : ℤ) + 2 * b * y ^ 2 - a
    refine ⟨2 * a' - b, ?_⟩
    have hrec_odd : chebT (2 * (n + 1) + 1) y =
        2 * y * chebT (2 * (n + 1)) y - chebT (2 * n + 1) y := by
      have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h1, h2]; rfl
    rw [hrec_odd, h_even, hb, pow_succ]
    push_cast
    ring

/-- **Lemma 41 (Multi-Witness Chebyshev Rank Amplification)**:
For odd `k₀ ≥ 1`, odd `m ≥ 1`, and prime `q`, if `(chebT k₀ x) % (q : ℤ) = 0` and
`(chebT k₀ x) % ((q : ℤ) ^ 2) ≠ 0`, then `(chebT (k₀ * m) x) % ((q : ℤ) ^ 2) = 0` forces
`(q : ℤ) ∣ (m : ℤ)` (`q ∣ m`). -/
theorem chebT_rank_amplification {k₀ m q : ℕ} (x : ℤ)
    (_hk₀ : Odd k₀) (hm : Odd m) (hq : Nat.Prime q)
    (hdiv1 : chebT k₀ x % (q : ℤ) = 0)
    (hndiv2 : chebT k₀ x % ((q : ℤ) ^ 2) ≠ 0)
    (hm_div2 : chebT (k₀ * m) x % ((q : ℤ) ^ 2) = 0) :
    (q : ℤ) ∣ (m : ℤ) := by
  set y := chebT k₀ x
  have hcomp : chebT (k₀ * m) x = chebT m y := by
    rw [mul_comm, chebT_mul]
  rcases Int.dvd_of_emod_eq_zero hdiv1 with ⟨c, hy_eq⟩
  have hq_not_c : ¬ (q : ℤ) ∣ c := by
    rintro ⟨t, rfl⟩
    apply hndiv2
    have hq2_y : (q : ℤ) ^ 2 ∣ y := ⟨t, by rw [hy_eq]; ring⟩
    exact Int.emod_eq_zero_of_dvd hq2_y
  rcases hm with ⟨r, rfl⟩
  obtain ⟨_, ⟨b, hb⟩⟩ := chebT_even_odd_mod_cube r y
  have hq2_Tm : (q : ℤ) ^ 2 ∣ chebT (2 * r + 1) y := by
    rw [← hcomp]
    exact Int.dvd_of_emod_eq_zero hm_div2
  rw [hb, hy_eq] at hq2_Tm
  have hq2_lin : (q : ℤ) ^ 2 ∣ (-1 : ℤ) ^ r * ((2 * r + 1 : ℕ) : ℤ) * ((q : ℤ) * c) := by
    rcases hq2_Tm with ⟨s, hs⟩
    exact ⟨s - b * (q : ℤ) * c ^ 3, by linarith [show ((q : ℤ) * c) ^ 3 = (q : ℤ) ^ 2 * ((q : ℤ) * c ^ 3) by ring]⟩
  rcases hq2_lin with ⟨u, hu⟩
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq_prod : (q : ℤ) ∣ ((-1 : ℤ) ^ r * ((2 * r + 1 : ℕ) : ℤ)) * c := by
    refine ⟨u, ?_⟩
    apply mul_left_cancel₀ hq0
    linarith
  have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_left : (q : ℤ) ∣ (-1 : ℤ) ^ r * ((2 * r + 1 : ℕ) : ℤ) :=
    (hq_int_prime.dvd_or_dvd hq_prod).resolve_right hq_not_c
  have hq_not_sign : ¬ (q : ℤ) ∣ (-1 : ℤ) ^ r := by
    intro hds
    have hunit : IsUnit ((-1 : ℤ) ^ r) := (isUnit_neg_one (α := ℤ)).pow r
    exact hq_int_prime.not_isUnit (isUnit_of_dvd_unit hds hunit)
  exact (hq_int_prime.dvd_or_dvd hq_left).resolve_left hq_not_sign

/-- **Lemma 42 (Pell Wing-1 `T_1` Square Bounds)**:
If `1 ≤ d`, `1 ≤ u1`, `d' = d / Nat.gcd d u1`, and `t1 ^ 2 - (d : ℤ) * (u1 : ℤ) ^ 2 = 1`, then
`d' ≤ d`, `(d : ℤ) < t1 ^ 2`, and `(d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * t1 ^ 2`. -/
theorem pell_wing1_t1_sq_bounds {d u1 d' : ℕ} {t1 : ℤ}
    (hd : 1 ≤ d) (hu1 : 1 ≤ u1) (hd' : d' = d / Nat.gcd d u1)
    (hpell : t1 ^ 2 - (d : ℤ) * (u1 : ℤ) ^ 2 = 1) :
    d' ≤ d ∧ (d : ℤ) < t1 ^ 2 ∧ (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * t1 ^ 2 := by
  set g := Nat.gcd d u1
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left u1 hd
  have hdp_le : d' ≤ d := by rw [hd']; exact Nat.div_le_self d g
  have h_d_eq : d = d' * g := by
    rw [hd', mul_comm]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d u1)).symm
  have hg_le_u1 : g ≤ u1 := Nat.le_of_dvd hu1 (Nat.gcd_dvd_right d u1)
  have hd_le_dp_u1 : d ≤ d' * u1 := by
    rw [h_d_eq]
    exact Nat.mul_le_mul_left d' hg_le_u1
  have hd_lt_t1sq : (d : ℤ) < t1 ^ 2 := by
    have hu1_sq : (1 : ℤ) ≤ (u1 : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ (u1 : ℤ) := by omega
      nlinarith
    nlinarith
  have hd3_lt : (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * t1 ^ 2 := by
    have hcast_le : (d : ℤ) ≤ (d' : ℤ) * (u1 : ℤ) := by exact_mod_cast hd_le_dp_u1
    have hsq_le : (d : ℤ) ^ 2 ≤ (d' : ℤ) ^ 2 * (u1 : ℤ) ^ 2 := by
      have h0 : 0 ≤ (d : ℤ) := by omega
      have h1 : (d : ℤ) ^ 2 ≤ ((d' : ℤ) * (u1 : ℤ)) ^ 2 := pow_le_pow_left₀ h0 hcast_le 2
      linarith [show ((d' : ℤ) * (u1 : ℤ)) ^ 2 = (d' : ℤ) ^ 2 * (u1 : ℤ) ^ 2 by ring]
    have hd_pos_z : 0 < (d : ℤ) := by omega
    have hmul_d : (d : ℤ) ^ 3 ≤ (d' : ℤ) ^ 2 * ((d : ℤ) * (u1 : ℤ) ^ 2) := by
      have hstep := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hd_pos_z)
      linarith [show (d : ℤ) * (d : ℤ) ^ 2 = (d : ℤ) ^ 3 by ring,
        show (d : ℤ) * ((d' : ℤ) ^ 2 * (u1 : ℤ) ^ 2) = (d' : ℤ) ^ 2 * ((d : ℤ) * (u1 : ℤ) ^ 2) by ring]
    have hdp_pos : 1 ≤ d' := by
      by_contra h0
      have : d' = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, zero_mul] at h_d_eq; omega
    have hdp2_pos : 1 ≤ (d' : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ (d' : ℤ) := by omega
      nlinarith
    have hpell' : (d : ℤ) * (u1 : ℤ) ^ 2 = t1 ^ 2 - 1 := by linarith
    rw [hpell'] at hmul_d
    nlinarith
  exact ⟨hdp_le, hd_lt_t1sq, hd3_lt⟩

/-- **Theorem 43 (`wing1_analytic_gt_250000`)**:
For every Wing-1 kernel with `250000 < d`, `3 ≤ d'`, `d' ≤ d`, `Odd d'`, `1 ≤ T_1`, and
`(d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * T_1 ^ 2`, one has `(10 : ℤ) ^ 23 < chebT d' T_1`. -/
theorem wing1_analytic_gt_250000 {d d' : ℕ} {T_1 : ℤ}
    (hd : 250000 < d) (hd'3 : 3 ≤ d') (hd'_le : d' ≤ d) (hd'_odd : Odd d')
    (hT1_pos : 1 ≤ T_1) (hbound : (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * T_1 ^ 2) :
    (10 : ℤ) ^ 23 < chebT d' T_1 := by
  have hd_z : (250001 : ℤ) ≤ (d : ℤ) := by omega
  have hdp_z_le : (d' : ℤ) ≤ (d : ℤ) := by omega
  have hT1_gt500 : (501 : ℤ) ≤ T_1 := by
    have hdp2_d : (d' : ℤ) ^ 2 * (d : ℤ) ≤ (d : ℤ) ^ 3 := by
      have hsq : (d' : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 :=
        pow_le_pow_left₀ (by omega) hdp_z_le 2
      have hm := mul_le_mul_of_nonneg_right hsq (by omega : 0 ≤ (d : ℤ))
      linarith [show (d : ℤ) ^ 2 * (d : ℤ) = (d : ℤ) ^ 3 by ring]
    have hdp2_lt : (d' : ℤ) ^ 2 * (d : ℤ) < (d' : ℤ) ^ 2 * T_1 ^ 2 :=
      lt_of_le_of_lt hdp2_d hbound
    have hdp2_pos : 0 < (d' : ℤ) ^ 2 := by positivity
    have hd_lt_sq : (d : ℤ) < T_1 ^ 2 := lt_of_mul_lt_mul_left hdp2_lt (le_of_lt hdp2_pos)
    nlinarith
  by_cases h3 : d' = 3
  · subst h3
    have hd3_min : (250001 : ℤ) ^ 3 ≤ (d : ℤ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hd_z 3
    norm_num at hbound
    have h9T1 : (250001 : ℤ) ^ 3 < 9 * T_1 ^ 2 := by linarith
    have hT1_min : (41666917 : ℤ) ≤ T_1 := by
      by_contra hlt
      have hle : T_1 ≤ 41666916 := by linarith
      have hsq : T_1 ^ 2 ≤ 41666916 ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
      norm_num at h9T1 hsq
      linarith
    rw [chebT_three]
    have h1 : (41666917 : ℤ) ^ 2 ≤ T_1 ^ 2 := pow_le_pow_left₀ (by norm_num) hT1_min 2
    have h2 : (41666917 : ℤ) * (4 * 41666917 ^ 2 - 3) ≤ T_1 * (4 * T_1 ^ 2 - 3) :=
      mul_le_mul hT1_min (by linarith) (by norm_num) (by linarith)
    have h3_num : (10 : ℤ) ^ 23 < (41666917 : ℤ) * (4 * 41666917 ^ 2 - 3) := by norm_num
    linarith
  · have hd'5 : 5 ≤ d' := by rcases hd'_odd with ⟨k, hk⟩; omega
    by_cases h100 : d' ≤ 100
    · have hdp2_le : (d' : ℤ) ^ 2 ≤ 10000 := by
        have : (d' : ℤ) ≤ 100 := by omega
        nlinarith
      have hd3_min : (250001 : ℤ) ^ 3 ≤ (d : ℤ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hd_z 3
      have h10000_T1 : (250001 : ℤ) ^ 3 < 10000 * T_1 ^ 2 := by nlinarith
      have hT1_min : (1250008 : ℤ) ≤ T_1 := by
        by_contra hlt
        have hle : T_1 ≤ 1250007 := by linarith
        have hsq : T_1 ^ 2 ≤ 1250007 ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
        norm_num at h10000_T1 hsq
        linarith
      have hg := chebT_growth_lower_bound (by linarith : 2 ≤ T_1) (by omega : 1 ≤ d')
      have hpow4 : (2 * T_1 - 1) ^ 4 ≤ (2 * T_1 - 1) ^ (d' - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hpow_num : (2500015 : ℤ) ^ 4 ≤ (2 * T_1 - 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      have hmul_num : (10 : ℤ) ^ 23 < (1250008 : ℤ) * 2500015 ^ 4 := by norm_num
      have hchain : (1250008 : ℤ) * 2500015 ^ 4 ≤ T_1 * (2 * T_1 - 1) ^ (d' - 1) :=
        mul_le_mul hT1_min (hpow_num.trans hpow4) (by norm_num) (by linarith)
      linarith
    · have hd'101 : 101 ≤ d' := by omega
      have hg := chebT_growth_lower_bound (by linarith : 2 ≤ T_1) (by omega : 1 ≤ d')
      have hpow8 : (2 * T_1 - 1) ^ 8 ≤ (2 * T_1 - 1) ^ (d' - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hpow_num : (1000 : ℤ) ^ 8 ≤ (2 * T_1 - 1) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 8
      have hmul_num : (10 : ℤ) ^ 23 < (501 : ℤ) * 1000 ^ 8 := by norm_num
      have hchain : (501 : ℤ) * 1000 ^ 8 ≤ T_1 * (2 * T_1 - 1) ^ (d' - 1) :=
        mul_le_mul hT1_gt500 (hpow_num.trans hpow8) (by norm_num) (by linarith)
      linarith

/-- **Concrete Wing-1 Lattice Refutation 1 (`(d, k) = (7, 7)`, `n = 130576328`)**:
`8 ^ 2 - 7 * 3 ^ 2 = 1`, `chebT 7 8 = 130576328`, `29 ∣ 130576328`, `¬ 29 ^ 2 ∣ 130576328`,
hence `¬ IsPowerful 130576328` and `¬ IsPowerfulTriple 130576328`. -/
theorem wing1_d7_k7_not_powerful :
    (8 : ℤ) ^ 2 - 7 * (3 : ℤ) ^ 2 = 1 ∧
      chebT 7 8 = 130576328 ∧
      29 ∣ 130576328 ∧ ¬ 29 ^ 2 ∣ 130576328 ∧
      ¬ IsPowerful 130576328 ∧ ¬ IsPowerfulTriple 130576328 := by
  have hp29 : Nat.Prime 29 := (prime_of_checkOddPrime (q := 29) (blocks := 1) (by decide)).1
  have hd1 : 29 ∣ 130576328 := by decide
  have hd2 : ¬ 29 ^ 2 ∣ 130576328 := by decide
  have hnp : ¬ IsPowerful 130576328 := fun hp => hd2 (hp.2 29 hp29 hd1)
  exact ⟨by decide, by decide, hd1, hd2, hnp, fun ht => hnp ht.2.2.1⟩

/-- **Concrete Wing-1 Lattice Refutation 2 (`(d, k) = (15, 15)`, `n = 13837575261124`)**:
`4 ^ 2 - 15 * 1 ^ 2 = 1`, `chebT 15 4 = 13837575261124`, `19 ∣ 13837575261124`,
`¬ 19 ^ 2 ∣ 13837575261124`, hence `¬ IsPowerful 13837575261124` and
`¬ IsPowerfulTriple 13837575261124`. -/
theorem wing1_d15_k15_not_powerful :
    (4 : ℤ) ^ 2 - 15 * (1 : ℤ) ^ 2 = 1 ∧
      chebT 15 4 = 13837575261124 ∧
      19 ∣ 13837575261124 ∧ ¬ 19 ^ 2 ∣ 13837575261124 ∧
      ¬ IsPowerful 13837575261124 ∧ ¬ IsPowerfulTriple 13837575261124 := by
  have hp19 : Nat.Prime 19 := (prime_of_checkOddPrime (q := 19) (blocks := 1) (by decide)).1
  have hd1 : 19 ∣ 13837575261124 := by decide
  have hd2 : ¬ 19 ^ 2 ∣ 13837575261124 := by decide
  have hnp : ¬ IsPowerful 13837575261124 := fun hp => hd2 (hp.2 19 hp19 hd1)
  exact ⟨by decide, by decide, hd1, hd2, hnp, fun ht => hnp ht.2.2.1⟩

/-- **Concrete Wing-1 Lattice Refutation 3 (`(d, k) = (7, 21)`,
`n = 8905398244301708746029224`)**: killed by `v_11(n) = 1`. -/
theorem wing1_d7_k21_not_powerful :
    chebT 21 8 = 8905398244301708746029224 ∧
      11 ∣ 8905398244301708746029224 ∧ ¬ 11 ^ 2 ∣ 8905398244301708746029224 ∧
      ¬ IsPowerful 8905398244301708746029224 ∧
      ¬ IsPowerfulTriple 8905398244301708746029224 := by
  have hp11 : Nat.Prime 11 := (prime_of_checkOddPrime (q := 11) (blocks := 1) (by decide)).1
  have hd1 : 11 ∣ 8905398244301708746029224 := by decide
  have hd2 : ¬ 11 ^ 2 ∣ 8905398244301708746029224 := by decide
  have hnp : ¬ IsPowerful 8905398244301708746029224 := fun hp => hd2 (hp.2 11 hp11 hd1)
  exact ⟨by decide, hd1, hd2, hnp, fun ht => hnp ht.2.2.1⟩

/-! ### Unconditional In-Kernel Two-Wing Exclusion up to `10 ^ 6` (Hence `z ^ 4 > 10 ^ 12`) -/

/-- All 24 odd primes `< 101` (`101 ^ 3 = 1,030,301 > 10 ^ 6 + 1`). -/
def oddPrimesLe97 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Divide `m` by `p` while divisible, at most `fuel` times. `stripPrimeBounded` detects valuation one. -/
def stripExtraAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | fuel + 1, p, m =>
    if m % p == 0 then stripExtraAux fuel p (m / p) else m

/-- For prime `p ≥ 3`, keep `m` if `p ∤ m`, return zero for exact valuation one, and otherwise
remove up to 14 factors of `p`. Here `p ^ 14 ≥ 3 ^ 14 > 1,000,001`. -/
def stripPrimeBounded (p m : ℕ) : ℕ :=
  if m % p == 0 then
    let m1 := m / p
    if m1 % p != 0 then 0
    else stripExtraAux 12 p (m1 / p)
  else m

/-- Strip a list of primes sequentially, short-circuiting on `0`. -/
def stripPrimesBounded : List ℕ → ℕ → ℕ
  | [], m => m
  | p :: ps, m =>
    if stripPrimeBounded p m == 0 then 0 else stripPrimesBounded ps (stripPrimeBounded p m)

/-- Structural binary search from `lo = 0` gives `⌊√target⌋` for `target < (2 ^ fuel) ^ 2`.
The sieve uses `fuel = 10` to avoid `WellFounded.fix` during reduction by `decide`. -/
def sqrtBinAux : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, target =>
    let mid := lo + 2 ^ fuel
    if target < mid * mid then sqrtBinAux fuel lo target
    else sqrtBinAux fuel mid target

/-- Exactness of `sqrtBinAux` on squares `a * a` (`lo ≤ a < lo + 2 ^ fuel`). -/
theorem sqrtBinAux_eq_of_sq : ∀ (fuel lo a : ℕ), lo ≤ a → a < lo + 2 ^ fuel →
    sqrtBinAux fuel lo (a * a) = a
  | 0, lo, a, hlo, hhi => by unfold sqrtBinAux; simp at hhi; omega
  | fuel + 1, lo, a, hlo, hhi => by
    unfold sqrtBinAux
    have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [pow_succ]; ring
    by_cases hlt : a < lo + 2 ^ fuel
    · have hsq_lt : a * a < (lo + 2 ^ fuel) * (lo + 2 ^ fuel) := Nat.mul_self_lt_mul_self hlt
      simp only [hsq_lt, ↓reduceIte]
      exact sqrtBinAux_eq_of_sq fuel lo a hlo hlt
    · have hge : lo + 2 ^ fuel ≤ a := by omega
      have hnot_lt : ¬ (a * a < (lo + 2 ^ fuel) * (lo + 2 ^ fuel)) := by
        have hle : (lo + 2 ^ fuel) * (lo + 2 ^ fuel) ≤ a * a := Nat.mul_le_mul hge hge
        omega
      simp only [hnot_lt, ↓reduceIte]
      exact sqrtBinAux_eq_of_sq fuel (lo + 2 ^ fuel) a hge (by omega)

/-- Exact `B ^ 3` powerfulness test on odd natural numbers `m ≤ 1,000,001`: strips `oddPrimesLe97` and
checks whether the cofactor is an exact integer square (`r * r == rem` via `sqrtBinAux 10 0 rem`). -/
def checkOddPowerfulLeMillion (m : ℕ) : Bool :=
  let rem := stripPrimesBounded oddPrimesLe97 m
  (rem != 0) &&
    let r := sqrtBinAux 10 0 rem
    r * r == rem

/-- For prime `p ≥ 3` and `1 ≤ m < p ^ fuel`, `stripExtraAux fuel p m` removes a power of `p`
and leaves a positive cofactor prime to `p`. -/
theorem stripExtraAux_spec : ∀ (fuel p m : ℕ), 3 ≤ p → Nat.Prime p → 1 ≤ m → m < p ^ fuel →
    ∃ k m' : ℕ, stripExtraAux fuel p m = m' ∧ m = p ^ k * m' ∧ 1 ≤ m' ∧ ¬ p ∣ m'
  | 0, _, m, _, _, hm1, hlt => by simp at hlt; omega
  | fuel + 1, p, m, hp3, hp, hm1, hlt => by
    unfold stripExtraAux
    by_cases hdiv : m % p = 0
    · have hbeq : (m % p == 0) = true := beq_iff_eq.mpr hdiv
      simp only [hbeq, ↓reduceIte]
      have hp_dvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' hp_dvd).symm
      have hdiv_pos : 1 ≤ m / p := by
        by_contra h0
        have : m / p = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hm_eq; omega
      have hdiv_lt : m / p < p ^ fuel := by
        rw [pow_succ'] at hlt
        nlinarith
      obtain ⟨k, m', hres, hdiv_eq, hm'1, hndvd⟩ :=
        stripExtraAux_spec fuel p (m / p) hp3 hp hdiv_pos hdiv_lt
      refine ⟨k + 1, m', hres, ?_, hm'1, hndvd⟩
      rw [hm_eq, hdiv_eq, pow_succ']
      ring
    · have hbeq : (m % p == 0) = false := beq_false_of_ne hdiv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨0, m, rfl, by simp, hm1, ?_⟩
      intro hdvd
      exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)

/-- Divisibility of `stripExtraAux`. -/
theorem stripExtraAux_dvd : ∀ (fuel p m : ℕ), stripExtraAux fuel p m ∣ m
  | 0, _, m => dvd_refl m
  | fuel + 1, p, m => by
    unfold stripExtraAux
    split_ifs with hy
    · exact (stripExtraAux_dvd fuel p (m / p)).trans
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hy)))
    · exact dvd_refl m

/-- Nonzero outputs of `stripPrimeBounded` divide their input. -/
theorem stripPrimeBounded_dvd {p m : ℕ} (hne : stripPrimeBounded p m ≠ 0) :
    stripPrimeBounded p m ∣ m := by
  dsimp only [stripPrimeBounded] at hne ⊢
  split_ifs at hne ⊢ with h1 h2
  · exact absurd rfl hne
  · have hp_dvd_m : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have hp_dvd_m1 : p ∣ m / p := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    exact (stripExtraAux_dvd 12 p (m / p / p)).trans
      ((Nat.div_dvd_of_dvd hp_dvd_m1).trans (Nat.div_dvd_of_dvd hp_dvd_m))
  · exact dvd_refl m

/-- Nonzero outputs of `stripPrimesBounded` divide their input. -/
theorem stripPrimesBounded_dvd : ∀ (ps : List ℕ) (m : ℕ),
    stripPrimesBounded ps m ≠ 0 → stripPrimesBounded ps m ∣ m
  | [], m, _ => dvd_refl m
  | p :: ps, m, hne => by
    unfold stripPrimesBounded at hne ⊢
    by_cases hm'0 : stripPrimeBounded p m = 0
    · simp [hm'0] at hne
    · have hb : (stripPrimeBounded p m == 0) = false := beq_false_of_ne hm'0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      exact (stripPrimesBounded_dvd ps (stripPrimeBounded p m) hne).trans
        (stripPrimeBounded_dvd hm'0)

/-- Completeness of `stripPrimeBounded` on `IsPowerful m` (`1 ≤ m ≤ 1,000,001`). -/
theorem stripPrimeBounded_spec {p m : ℕ} (hp3 : 3 ≤ p) (hp : Nat.Prime p)
    (hm_le : m ≤ 1000001) (hm_odd : Odd m) (hm_pow : IsPowerful m) :
    let m' := stripPrimeBounded p m
    1 ≤ m' ∧ m' ≤ m ∧ Odd m' ∧ IsPowerful m' ∧ ¬ p ∣ m' := by
  unfold stripPrimeBounded
  by_cases hdiv : m % p = 0
  · have hbeq : (m % p == 0) = true := beq_iff_eq.mpr hdiv
    simp only [hbeq, ↓reduceIte]
    have hp_dvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdiv
    have hp2_dvd : p ^ 2 ∣ m := hm_pow.2 p hp hp_dvd
    have hm1_div : (m / p) % p = 0 := by
      rcases hp2_dvd with ⟨c, hc⟩
      have hm_div_p : m / p = p * c := by
        have : m = p * (p * c) := by rw [hc]; ring
        rw [this, Nat.mul_div_cancel_left _ hp.pos]
      rw [hm_div_p, Nat.mul_mod_right]
    have hbne : ((m / p) % p != 0) = false := by simp [hm1_div]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    set m2 := m / p / p
    have hm_eq_p2 : m = p ^ 2 * m2 := by
      rcases hp2_dvd with ⟨c, hc⟩
      have hm1 : m / p = p * c := by
        have : m = p * (p * c) := by rw [hc]; ring
        rw [this, Nat.mul_div_cancel_left _ hp.pos]
      have hm2 : m2 = c := by
        dsimp [m2]; rw [hm1, Nat.mul_div_cancel_left _ hp.pos]
      rw [hm2, hc]
    have hm2_pos : 1 ≤ m2 := by
      by_contra h0
      have : m2 = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hm_eq_p2
      have := hm_pow.1; omega
    have hm2_lt : m2 < p ^ 12 := by
      have h3_12 : 1000001 < 3 ^ 12 * 9 := by norm_num
      have hp12 : 3 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp3 12
      have hp2_9 : 9 ≤ p ^ 2 := by nlinarith
      nlinarith
    obtain ⟨k, m', hres, hm2_eq, hm'1, hndvd⟩ :=
      stripExtraAux_spec 12 p m2 hp3 hp hm2_pos hm2_lt
    rw [hres]
    have hm_tot : m = p ^ (k + 2) * m' := by
      rw [hm_eq_p2, hm2_eq]; ring
    have hm'_le : m' ≤ m := Nat.le_of_dvd hm_pow.1 ⟨p ^ (k + 2), by rw [hm_tot, mul_comm]⟩
    have hm'_odd : Odd m' := hm_odd.of_dvd_nat ⟨p ^ (k + 2), by rw [hm_tot, mul_comm]⟩
    have hcop : Nat.Coprime (p ^ (k + 2)) m' :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (k + 2)
    have hm'_pow : IsPowerful m' :=
      ((isPowerful_coprime_mul_iff hcop).mp (hm_tot ▸ hm_pow)).2
    exact ⟨hm'1, hm'_le, hm'_odd, hm'_pow, hndvd⟩
  · have hbeq : (m % p == 0) = false := beq_false_of_ne hdiv
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hm_pow.1, le_refl m, hm_odd, hm_pow,
      fun hd => hdiv (Nat.mod_eq_zero_of_dvd hd)⟩

/-- Sequential invariant of `stripPrimesBounded`. -/
theorem stripPrimesBounded_spec : ∀ (ps : List ℕ) (m : ℕ),
    (∀ p ∈ ps, 3 ≤ p ∧ Nat.Prime p) →
    m ≤ 1000001 → Odd m → IsPowerful m →
    let rem := stripPrimesBounded ps m
    1 ≤ rem ∧ rem ≤ 1000001 ∧ Odd rem ∧ IsPowerful rem ∧ (∀ p ∈ ps, ¬ p ∣ rem)
  | [], m, _, hm_le, hm_odd, hm_pow =>
    ⟨hm_pow.1, hm_le, hm_odd, hm_pow, fun _ h => absurd h (List.not_mem_nil)⟩
  | p :: ps, m, hps, hm_le, hm_odd, hm_pow => by
    obtain ⟨hp3, hp⟩ := hps p List.mem_cons_self
    obtain ⟨hm'1, hm'_le, hm'_odd, hm'_pow, hnp_m'⟩ :=
      stripPrimeBounded_spec hp3 hp hm_le hm_odd hm_pow
    have hne0 : (stripPrimeBounded p m == 0) = false := beq_false_of_ne (by omega)
    unfold stripPrimesBounded
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hr1, hr_le, hr_odd, hr_pow, hr_nops⟩ :=
      stripPrimesBounded_spec ps (stripPrimeBounded p m)
        (fun q hq => hps q (List.mem_cons_of_mem p hq))
        (hm'_le.trans hm_le) hm'_odd hm'_pow
    refine ⟨hr1, hr_le, hr_odd, hr_pow, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq_ps
    · intro hdiv_rem
      exact hnp_m' (hdiv_rem.trans (stripPrimesBounded_dvd ps (stripPrimeBounded q m) (by omega)))
    · exact hr_nops q hq_ps

/-- Every odd prime `< 101` lies in `oddPrimesLe97` and every entry of `oddPrimesLe97` is an odd
prime `≥ 3`. -/
theorem oddPrimesLe97_complete :
    (∀ p ∈ oddPrimesLe97, 3 ≤ p ∧ checkOddPrime p 1 = true) ∧
      (∀ p < 101, 3 ≤ p → p % 2 = 1 → oddNoDiv2D 1 3 p = true → p ∈ oddPrimesLe97) := by
  decide

/-- Completeness of `checkOddPowerfulLeMillion`: if `Odd m`, `m ≤ 1,000,001`, and `IsPowerful m`,
then `checkOddPowerfulLeMillion m = true`. -/
theorem checkOddPowerfulLeMillion_complete {m : ℕ}
    (hm_le : m ≤ 1000001) (hm_odd : Odd m) (hm_pow : IsPowerful m) :
    checkOddPowerfulLeMillion m = true := by
  have hps_prime : ∀ p ∈ oddPrimesLe97, 3 ≤ p ∧ Nat.Prime p := by
    intro p hp_mem
    obtain ⟨hp3, hchk⟩ := oddPrimesLe97_complete.1 p hp_mem
    exact ⟨hp3, (prime_of_checkOddPrime hchk).1⟩
  obtain ⟨hr1, hr_le, hr_odd, hr_pow, hr_nops⟩ :=
    stripPrimesBounded_spec oddPrimesLe97 m hps_prime hm_le hm_odd hm_pow
  set rem := stripPrimesBounded oddPrimesLe97 m
  obtain ⟨a, b, ha1, hb1, _, hrem_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree rem).mp hr_pow
  have hb_eq1 : b = 1 := by
    by_contra hb_ne1
    set q := b.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hb_ne1
    have hq_b : q ∣ b := Nat.minFac_dvd b
    have hq_rem : q ∣ rem := by
      rw [hrem_eq]
      exact (hq_b.trans (dvd_pow_self b (by norm_num))).trans (dvd_mul_left _ _)
    have hq_ne2 : q ≠ 2 := by
      intro hq2
      rw [hq2] at hq_rem
      rcases hr_odd with ⟨k, hk⟩
      rcases hq_rem with ⟨t, ht⟩
      omega
    have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hq_odd_mod : q % 2 = 1 := Nat.odd_iff.mp (hq_prime.odd_of_ne_two hq_ne2)
    have hq_ge101 : 101 ≤ q := by
      by_contra hlt101
      have hlt : q < 101 := by omega
      have hall2 : ∀ (k cur : ℕ), 2 ≤ cur → oddNoDivAux k cur q = true := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k' ih =>
          intro cur hcur2
          simp only [oddNoDivAux, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            bne_iff_ne, ne_eq]
          refine ⟨?_, ih (cur + 2) (by omega)⟩
          by_cases hle : q ≤ cur
          · exact Or.inl hle
          · right
            intro hmod
            rcases hq_prime.eq_one_or_self_of_dvd cur (Nat.dvd_of_mod_eq_zero hmod) with
              heq1 | heqq <;> omega
      have hnodiv : oddNoDiv2D 1 3 q = true := by
        simp [oddNoDiv2D, hall2 32 3 (by omega)]
      have hmem : q ∈ oddPrimesLe97 :=
        oddPrimesLe97_complete.2 q hlt hq_ge3 hq_odd_mod hnodiv
      exact hr_nops q hmem hq_rem
    have hq3_le : 101 ^ 3 ≤ b ^ 3 :=
      (Nat.pow_le_pow_left hq_ge101 3).trans (Nat.pow_le_pow_left (Nat.le_of_dvd hb1 hq_b) 3)
    have hb3_le_rem : b ^ 3 ≤ rem := by
      rw [hrem_eq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos ha1)
    omega
  subst hb_eq1
  have hrem_aa : rem = a * a := by rw [hrem_eq]; ring
  have ha_lt_1024 : a < 0 + 2 ^ 10 := by
    have : a * a ≤ 1000001 := by rw [← hrem_aa]; exact hr_le
    nlinarith
  have hsqrt : sqrtBinAux 10 0 rem = a := by
    rw [hrem_aa]
    exact sqrtBinAux_eq_of_sq 10 0 a (Nat.zero_le a) ha_lt_1024
  unfold checkOddPowerfulLeMillion
  change (rem != 0 && (sqrtBinAux 10 0 rem * sqrtBinAux 10 0 rem == rem)) = true
  rw [hsqrt, ← hrem_aa]
  have hr_ne0 : rem ≠ 0 := by omega
  simp [hr_ne0]

/-- Stack-shallow inner `a` scan (`a = cur, ..., cur + cnt - 1`) with immediate early exit once
`1,000,000 < a * a * b3`. -/
def scanAChunk (b3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, a =>
    let n := a * a * b3
    if 1000000 < n then true
    else
      let ok :=
        if (4 ≤ n) && (n % 4 == 0) then
          !(checkOddPowerfulLeMillion (n - 1) && checkOddPowerfulLeMillion (n + 1))
        else true
      ok && scanAChunk b3 cnt (a + 1)

/-- Two-level `32 × 32` `a`-scan covering `a ∈ [1, 1024]` (`1000 < 1025`, depth `32`) with immediate
early exit once `1,000,000 < cur * cur * b3`. -/
def scanA2D (b3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | blocks + 1, cur =>
    if 1000000 < cur * cur * b3 then true
    else scanAChunk b3 32 cur && scanA2D b3 blocks (cur + 32)

/-- Two-level `4 × 25` `b`-scan covering `b ∈ [1, 100]` (`depth ≤ 25`). -/
def scanBChunk : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, b =>
    scanA2D (b * b * b) 32 1 && scanBChunk cnt (b + 1)

/-- Full stack-shallow two-wing scan over `b ∈ [1, 100]` (`4` chunks of `25`). -/
def checkNoPowerfulTripleLeMillion : Bool :=
  scanBChunk 25 1 && scanBChunk 25 26 && scanBChunk 25 51 && scanBChunk 25 76

/-- Soundness of `scanAChunk` at any `a ∈ [cur, cur + cnt)`. -/
theorem scanAChunk_sound : ∀ (b3 cnt cur a : ℕ),
    scanAChunk b3 cnt cur = true → cur ≤ a → a < cur + cnt →
    4 ≤ a * a * b3 → a * a * b3 ≤ 1000000 → (a * a * b3) % 4 = 0 →
    ¬ (checkOddPowerfulLeMillion (a * a * b3 - 1) = true ∧
       checkOddPowerfulLeMillion (a * a * b3 + 1) = true)
  | _, 0, cur, a, _, hge, hlt, _, _, _ => by omega
  | b3, cnt + 1, cur, a, hok, hge, hlt, h4le, hle, hmod4 => by
    unfold scanAChunk at hok
    have hcur_le : cur * cur * b3 ≤ 1000000 :=
      (Nat.mul_le_mul_right b3 (Nat.mul_le_mul hge hge)).trans hle
    have hnot_gt : ¬ (1000000 < cur * cur * b3) := by omega
    simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : a = cur
    · subst heq
      rcases hok with ⟨hok1, _⟩
      simp only [h4le, decide_true, hmod4, beq_self_eq_true, true_and, ↓reduceIte] at hok1
      rintro ⟨hm1, hp1⟩
      simp [hm1, hp1] at hok1
    · exact scanAChunk_sound b3 cnt (cur + 1) a hok.2 (by omega) (by omega) h4le hle hmod4

/-- Soundness of `scanA2D` at any `a ∈ [cur, cur + 32 * blocks)`. -/
theorem scanA2D_sound : ∀ (b3 blocks cur a : ℕ),
    scanA2D b3 blocks cur = true → cur ≤ a → a < cur + 32 * blocks →
    4 ≤ a * a * b3 → a * a * b3 ≤ 1000000 → (a * a * b3) % 4 = 0 →
    ¬ (checkOddPowerfulLeMillion (a * a * b3 - 1) = true ∧
       checkOddPowerfulLeMillion (a * a * b3 + 1) = true)
  | _, 0, cur, a, _, hge, hlt, _, _, _ => by omega
  | b3, blocks + 1, cur, a, hok, hge, hlt, h4le, hle, hmod4 => by
    unfold scanA2D at hok
    have hcur_le : cur * cur * b3 ≤ 1000000 :=
      (Nat.mul_le_mul_right b3 (Nat.mul_le_mul hge hge)).trans hle
    have hnot_gt : ¬ (1000000 < cur * cur * b3) := by omega
    simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases hchunk : a < cur + 32
    · exact scanAChunk_sound b3 32 cur a hok.1 hge hchunk h4le hle hmod4
    · exact scanA2D_sound b3 blocks (cur + 32) a hok.2 (by omega) (by omega)
        h4le hle hmod4

/-- Soundness of `scanBChunk` at any `b ∈ [cur, cur + cnt)`. -/
theorem scanBChunk_sound : ∀ (cnt cur b a : ℕ),
    scanBChunk cnt cur = true → cur ≤ b → b < cur + cnt → 1 ≤ a →
    4 ≤ a * a * (b * b * b) → a * a * (b * b * b) ≤ 1000000 →
    (a * a * (b * b * b)) % 4 = 0 →
    ¬ (checkOddPowerfulLeMillion (a * a * (b * b * b) - 1) = true ∧
       checkOddPowerfulLeMillion (a * a * (b * b * b) + 1) = true)
  | 0, cur, b, _, _, hge, hlt, _, _, _, _ => by omega
  | cnt + 1, cur, b, a, hok, hge, hlt, ha1, h4le, hle, hmod4 => by
    simp only [scanBChunk, Bool.and_eq_true] at hok
    by_cases heq : b = cur
    · subst heq
      have hb_pos : 1 ≤ b := by
        by_contra hb0
        have : b = 0 := Nat.eq_zero_of_not_pos hb0
        subst this; simp at h4le
      have hb3_ge1 : 1 ≤ b * b * b := Nat.mul_pos (Nat.mul_pos hb_pos hb_pos) hb_pos
      have ha2_le : a * a ≤ 1000000 := by
        calc
          a * a ≤ a * a * (b * b * b) := Nat.le_mul_of_pos_right _ hb3_ge1
          _ ≤ 1000000 := hle
      have ha_le_1000 : a ≤ 1000 := by nlinarith
      exact scanA2D_sound (b * b * b) 32 1 a hok.1 ha1 (by omega) h4le hle hmod4
    · exact scanBChunk_sound cnt (cur + 1) b a hok.2 (by omega) (by omega) ha1 h4le hle hmod4

/-- Pure-kernel evaluation (`by decide`, zero `native_decide`) of `checkNoPowerfulTripleLeMillion`. -/
theorem checkNoPowerfulTripleLeMillion_true :
    checkNoPowerfulTripleLeMillion = true := by
  decide

/-- **Unconditional In-Kernel Two-Wing Exclusion (`no_powerfulTriple_le_million`)**:
No natural number `n ≤ 10 ^ 6` is the middle of a powerful triple `(n - 1, n, n + 1)`. -/
theorem no_powerfulTriple_le_million :
    ∀ n ≤ 10 ^ 6, ¬ IsPowerfulTriple n := by
  intro n hn_le ht
  obtain ⟨h4n, hn4, _, _, _⟩ := powerfulTriple_basic ht
  obtain ⟨a, b, ha1, hb1, _, hn_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree n).mp ht.2.2.1
  have hn_rw : n = a * a * (b * b * b) := by rw [hn_eq]; ring
  have hb_le100 : b ≤ 100 := by
    by_contra hgt
    have hb101 : 101 ≤ b := by omega
    have hb3 : 101 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb101 3
    have ha2_ge1 : 1 ≤ a ^ 2 := Nat.pow_pos ha1
    have : 101 ^ 3 ≤ n := by rw [hn_eq]; nlinarith
    omega
  have hm1_odd : Odd (n - 1) := by rw [Nat.odd_iff]; omega
  have hp1_odd : Odd (n + 1) := by rw [Nat.odd_iff]; omega
  have hm1_true : checkOddPowerfulLeMillion (n - 1) = true :=
    checkOddPowerfulLeMillion_complete (by omega) hm1_odd ht.2.1
  have hp1_true : checkOddPowerfulLeMillion (n + 1) = true :=
    checkOddPowerfulLeMillion_complete (by omega) hp1_odd ht.2.2.2
  have hchk := checkNoPowerfulTripleLeMillion_true
  simp only [checkNoPowerfulTripleLeMillion, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
  have hmod4 : (a * a * (b * b * b)) % 4 = 0 := by rw [← hn_rw]; omega
  have hnot : ¬ (checkOddPowerfulLeMillion (a * a * (b * b * b) - 1) = true ∧
      checkOddPowerfulLeMillion (a * a * (b * b * b) + 1) = true) := by
    by_cases hb25 : b < 26
    · exact scanBChunk_sound 25 1 b a hc1 hb1 hb25 ha1 (hn_rw ▸ hn4) (hn_rw ▸ hn_le) hmod4
    · by_cases hb50 : b < 51
      · exact scanBChunk_sound 25 26 b a hc2 (by omega) hb50 ha1
          (hn_rw ▸ hn4) (hn_rw ▸ hn_le) hmod4
      · by_cases hb75 : b < 76
        · exact scanBChunk_sound 25 51 b a hc3 (by omega) hb75 ha1
            (hn_rw ▸ hn4) (hn_rw ▸ hn_le) hmod4
        · exact scanBChunk_sound 25 76 b a hc4 (by omega) (by omega) ha1
            (hn_rw ▸ hn4) (hn_rw ▸ hn_le) hmod4
  rw [← hn_rw] at hnot
  exact hnot ⟨hm1_true, hp1_true⟩

/-- **Unconditional In-Kernel Fourth-Power Middle Bound (`fourth_power_middle_gt_trillion`)**:
Combining `squared_powerful_descent` (`Theorem 26`) with `no_powerfulTriple_le_million` proves
100% unconditionally inside the Lean 4 kernel that every fourth-power middle `n = z ^ 4` satisfies
`10 ^ 12 < z ^ 4` (`10 ^ 3 < z`). -/
theorem fourth_power_middle_gt_trillion {z : ℕ} (ht : IsPowerfulTriple (z ^ 4)) :
    10 ^ 3 < z ∧ 10 ^ 12 < z ^ 4 := by
  obtain ⟨_, hz4_ge4, _, _, _⟩ := powerfulTriple_basic ht
  have hz2_ge2 : 2 ≤ z ^ 2 := by
    by_contra hlt
    have : z ^ 2 = 0 ∨ z ^ 2 = 1 := by omega
    rcases this with h0 | h1
    · have : z = 0 := by nlinarith
      subst this; norm_num at hz4_ge4
    · have : z = 1 := by nlinarith
      subst this; norm_num at hz4_ge4
  have hz1 : 1 ≤ z := by nlinarith
  have hm_pow : IsPowerful (z ^ 2) := isPowerful_pow hz1 (by norm_num)
  have hsq : z ^ 4 = (z ^ 2) ^ 2 := by ring
  obtain ⟨_, _, _, htz2, _⟩ := squared_powerful_descent hm_pow (hsq ▸ ht)
  have hz2_gt : 10 ^ 6 < z ^ 2 := by
    by_contra hle
    exact no_powerfulTriple_le_million (z ^ 2) (by omega) htz2
  have hz_gt : 10 ^ 3 < z := by
    by_contra hle
    have : z ^ 2 ≤ (10 ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at this
    omega
  have hz4_gt : 10 ^ 12 < z ^ 4 := by
    have : (10 ^ 3 + 1) ^ 4 ≤ z ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  exact ⟨hz_gt, hz4_gt⟩

/-! ## 2. Results 49–55: Integer-Power ABC Cutoffs & Reyssat Comparisons -/

/-- For positive `m`, `rad m = ∏_{p ∣ m} p` over primes. The empty product gives `rad 0 = 1`. -/
def rad (m : ℕ) : ℕ := m.primeFactors.prod id

/-- For positive `m`, `rad'(m) = ∏_{p ∣ m, p ∤ d} p` over primes, with `radPrimeToD 0 d = 1`. -/
def radPrimeToD (m d : ℕ) : ℕ :=
  (m.primeFactors.filter fun p => ¬ p ∣ d).prod id

/-- `rad 1 = 1`. -/
theorem rad_one : rad 1 = 1 := by simp [rad]

/-- For `1 ≤ m`, `rad m ∣ m` and `1 ≤ rad m ≤ m`. -/
theorem rad_dvd_and_le {m : ℕ} (hm : 1 ≤ m) :
    rad m ∣ m ∧ 1 ≤ rad m ∧ rad m ≤ m := by
  have hdvd : rad m ∣ m := by simpa [rad] using Nat.prod_primeFactors_dvd m
  have hle : rad m ≤ m := Nat.le_of_dvd hm hdvd
  have hpos : 1 ≤ rad m := by
    by_contra h0
    have hz : rad m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_dvd_iff] at hdvd
    omega
  exact ⟨hdvd, hpos, hle⟩

/-- For `1 ≤ k`, `rad (m ^ k) = rad m`. -/
theorem rad_pow {m k : ℕ} (hk : 1 ≤ k) :
    rad (m ^ k) = rad m := by
  unfold rad
  rw [Nat.primeFactors_pow m (by omega)]

/-- For coprime positive integers `m, n`, `rad (m * n) = rad m * rad n`. -/
theorem rad_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    rad (m * n) = rad m * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.prod_union hcop.disjoint_primeFactors]

/-- Submultiplicativity of `rad` on arbitrary positive integers: `rad (m * n) ≤ rad m * rad n`. -/
theorem rad_mul_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rad (m * n) ≤ rad m * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  set A := m.primeFactors
  set B := n.primeFactors
  have hunion : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
  apply Nat.mul_le_mul_left
  exact Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- For `Squarefree b` (`1 ≤ b`), `rad b = b`. -/
theorem rad_of_squarefree {b : ℕ} (hb : Squarefree b) :
    rad b = b := by
  simpa [rad] using Nat.prod_primeFactors_of_squarefree hb

/-- Arithmetic helper on `n ^ 2 - 1` for `2 ≤ n`. -/
theorem sq_sub_one_pos_and_fac {n : ℕ} (hn2 : 2 ≤ n) :
    1 ≤ n ^ 2 - 1 ∧ n ^ 2 - 1 < n ^ 2 ∧ n ^ 2 - 1 = (n - 1) * (n + 1) := by
  have hn2_ge4 : 4 ≤ n ^ 2 := by nlinarith
  refine ⟨by omega, by omega, ?_⟩
  zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by omega]
  ring

/-- **Fundamental Powerful Radical Bound**:
Whenever `m = a ^ 2 * b ^ 3` with `1 ≤ a` and `1 ≤ b`, `rad m ^ 2 * b ≤ m`. -/
theorem rad_sq_mul_le_of_sq_mul_cube {m a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m = a ^ 2 * b ^ 3) :
    rad m ^ 2 * b ≤ m := by
  have hpf : m.primeFactors = (a * b).primeFactors := by
    rw [hm, Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow a (by norm_num), Nat.primeFactors_pow b (by norm_num),
      Nat.primeFactors_mul (by omega) (by omega)]
  have hrad_eq : rad m = rad (a * b) := by unfold rad; rw [hpf]
  have hrad_le : rad (a * b) ≤ a * b := (rad_dvd_and_le (Nat.mul_pos ha hb)).2.2
  rw [hrad_eq]
  calc
    rad (a * b) ^ 2 * b ≤ (a * b) ^ 2 * b :=
      Nat.mul_le_mul_right b (Nat.pow_le_pow_left hrad_le 2)
    _ = a ^ 2 * b ^ 3 := by ring
    _ = m := hm.symm

/-- **Theorem 49 (`abc_global_radical_slack` — 100% Unconditional)**:
For every powerful triple `(n - 1, n, n + 1)`, setting `(A, B, C) = (n ^ 2 - 1, 1, n ^ 2)`,
one has `196 * rad (n * (n ^ 2 - 1)) ^ 4 < n ^ 6` (`q(A, B, C) > 4 / 3` with exact 2-adic/mod-8
slack factor `14`). -/
theorem abc_global_radical_slack {n : ℕ} (ht : IsPowerfulTriple n) :
    196 * rad (n * (n ^ 2 - 1)) ^ 4 < n ^ 6 := by
  obtain ⟨h4n, hn4, hcop_mp, hcop_mn, hcop_np⟩ := powerfulTriple_basic ht
  obtain ⟨a_m, b_m, ham1, hbm1, hsq_m, hm_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree (n - 1)).mp ht.2.1
  obtain ⟨a_p, b_p, hap1, hbp1, hsq_p, hp_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree (n + 1)).mp ht.2.2.2
  obtain ⟨_, _, _, _, _, hd_ge7, hsplit⟩ :=
    powerfulTriple_mod8_split ht hsq_m hsq_p hm_eq hp_eq
  obtain ⟨e, u, hu_odd, hu1, hn_2eu⟩ := exists_two_pow_mul_odd_pos (by omega : 1 ≤ n)
  have he2 : 2 ≤ e := by
    by_contra hlt
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl
    · simp at hn_2eu; rw [hn_2eu] at h4n
      rcases hu_odd with ⟨k, rfl⟩; omega
    · rcases hu_odd with ⟨k, rfl⟩; omega
  have hcop_2u : Nat.Coprime (2 ^ e) u := (Nat.coprime_two_left.mpr hu_odd).pow_left e
  have hu_pow : IsPowerful u :=
    ((isPowerful_coprime_mul_iff hcop_2u).mp (hn_2eu ▸ ht.2.2.1)).2
  obtain ⟨a_u, b_u, hau1, hbu1, _, hu_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree u).mp hu_pow
  have hslack_ge14 : 14 ≤ 2 ^ (e - 2) * b_u * (b_m * b_p) := by
    rcases hsplit with ⟨h8, _, _⟩ | ⟨_, _, _, hd15, _⟩
    · have he3 : 3 ≤ e := by
        by_contra he_lt3
        have he_eq2 : e = 2 := by omega
        rw [he_eq2] at hn_2eu
        rcases hu_odd with ⟨k, rfl⟩
        omega
      have h2_ge2 : 2 ≤ 2 ^ (e - 2) := by
        calc
          2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (e - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 2 ≤ 2 ^ (e - 2) * b_u :=
        le_trans h2_ge2 (Nat.le_mul_of_pos_right _ hbu1)
      calc
        14 = 2 * 7 := rfl
        _ ≤ (2 ^ (e - 2) * b_u) * (b_m * b_p) := Nat.mul_le_mul h1 hd_ge7
    · have h2_pos : 1 ≤ 2 ^ (e - 2) := Nat.one_le_pow (e - 2) 2 (by norm_num)
      have h1 : 1 ≤ 2 ^ (e - 2) * b_u := Nat.mul_pos h2_pos hbu1
      calc
        14 ≤ 1 * 15 := by decide
        _ ≤ (2 ^ (e - 2) * b_u) * (b_m * b_p) := Nat.mul_le_mul h1 hd15
  obtain ⟨hn2_pos, hn2_lt, hn2_fac⟩ := sq_sub_one_pos_and_fac (by omega : 2 ≤ n)
  have hrad2 : rad 2 = 2 := rad_of_squarefree Nat.prime_two.squarefree
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
  have hrad_n : rad n = 2 * rad u := by
    rw [hn_2eu, rad_mul_of_coprime h2e_pos hu1 hcop_2u, rad_pow (by omega : 1 ≤ e), hrad2]
  have hrad_u_ineq : rad u ^ 2 * b_u ≤ u :=
    rad_sq_mul_le_of_sq_mul_cube hau1 hbu1 hu_eq
  have hrad_n_ineq : rad n ^ 2 * (2 ^ (e - 2) * b_u) ≤ n := by
    have h4_2e : 4 * 2 ^ (e - 2) = 2 ^ e := by
      have : e = 2 + (e - 2) := by omega
      conv_rhs => rw [this, pow_add]
      norm_num
    calc
      rad n ^ 2 * (2 ^ (e - 2) * b_u)
          = (4 * 2 ^ (e - 2)) * (rad u ^ 2 * b_u) := by rw [hrad_n]; ring
      _ = 2 ^ e * (rad u ^ 2 * b_u) := by rw [h4_2e]
      _ ≤ 2 ^ e * u := Nat.mul_le_mul_left _ hrad_u_ineq
      _ = n := hn_2eu.symm
  have hrad_n2 : rad (n ^ 2 - 1) = rad (n - 1) * rad (n + 1) := by
    rw [hn2_fac, rad_mul_of_coprime (by omega) (by omega) hcop_mp]
  have hrad_m_ineq : rad (n - 1) ^ 2 * b_m ≤ n - 1 :=
    rad_sq_mul_le_of_sq_mul_cube ham1 hbm1 hm_eq
  have hrad_p_ineq : rad (n + 1) ^ 2 * b_p ≤ n + 1 :=
    rad_sq_mul_le_of_sq_mul_cube hap1 hbp1 hp_eq
  have hrad_n2_ineq : rad (n ^ 2 - 1) ^ 2 * (b_m * b_p) ≤ n ^ 2 - 1 := by
    rw [hrad_n2, hn2_fac]
    calc
      (rad (n - 1) * rad (n + 1)) ^ 2 * (b_m * b_p)
          = (rad (n - 1) ^ 2 * b_m) * (rad (n + 1) ^ 2 * b_p) := by ring
      _ ≤ (n - 1) * (n + 1) := Nat.mul_le_mul hrad_m_ineq hrad_p_ineq
  have hcop_n_n2 : Nat.Coprime n (n ^ 2 - 1) := by
    rw [hn2_fac]
    exact hcop_mn.symm.mul_right hcop_np
  have hrad_tot : rad (n * (n ^ 2 - 1)) = rad n * rad (n ^ 2 - 1) :=
    rad_mul_of_coprime (by omega) hn2_pos hcop_n_n2
  have h14_rad2 : 14 * rad (n * (n ^ 2 - 1)) ^ 2 ≤ n * (n ^ 2 - 1) := by
    calc
      14 * rad (n * (n ^ 2 - 1)) ^ 2
          ≤ (2 ^ (e - 2) * b_u * (b_m * b_p)) * rad (n * (n ^ 2 - 1)) ^ 2 :=
            Nat.mul_le_mul_right _ hslack_ge14
      _ = (rad n ^ 2 * (2 ^ (e - 2) * b_u)) * (rad (n ^ 2 - 1) ^ 2 * (b_m * b_p)) := by
            rw [hrad_tot]; ring
      _ ≤ n * (n ^ 2 - 1) := Nat.mul_le_mul hrad_n_ineq hrad_n2_ineq
  have hsq_both : (14 * rad (n * (n ^ 2 - 1)) ^ 2) ^ 2 ≤ (n * (n ^ 2 - 1)) ^ 2 :=
    Nat.pow_le_pow_left h14_rad2 2
  have hn2_sub_lt : (n ^ 2 - 1) ^ 2 < (n ^ 2) ^ 2 :=
    Nat.pow_lt_pow_left hn2_lt (by norm_num)
  have hstrict : (n * (n ^ 2 - 1)) ^ 2 < n ^ 6 := by
    calc
      (n * (n ^ 2 - 1)) ^ 2 = n ^ 2 * (n ^ 2 - 1) ^ 2 := by ring
      _ < n ^ 2 * (n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hn2_sub_lt (by positivity)
      _ = n ^ 6 := by ring
  calc
    196 * rad (n * (n ^ 2 - 1)) ^ 4 = (14 * rad (n * (n ^ 2 - 1)) ^ 2) ^ 2 := by ring
    _ ≤ (n * (n ^ 2 - 1)) ^ 2 := hsq_both
    _ < n ^ 6 := hstrict

/-- **Proposition 50 (`even_sq_sub_one_ne_cube` — 100% Unconditional)**:
No even integer `n ≥ 2` satisfies `n ^ 2 - 1 = d ^ 3` (in particular, unit Pell cofactor
`U_k(d) = d` is unconditionally empty). -/
theorem even_sq_sub_one_ne_cube {n d : ℕ} (hn2 : 2 ≤ n) (heven : Even n) :
    n ^ 2 - 1 ≠ d ^ 3 := by
  intro heq
  rcases heven with ⟨k, hk⟩
  have hn_2k : n = 2 * k := by omega
  subst hn_2k
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, _, h2k_fac⟩ := sq_sub_one_pos_and_fac (by omega : 2 ≤ 2 * k)
  have hfac : (2 * k - 1) * (2 * k + 1) = d ^ 3 := by
    rw [← h2k_fac]; exact heq
  have hcop : Nat.Coprime (2 * k - 1) (2 * k + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (2 * k - 1) (2 * k + 1)
    have hg1 : g ∣ 2 * k - 1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
    have hgd : g ∣ 2 := by
      have : (2 * k + 1) - (2 * k - 1) = 2 := by omega
      rw [← this]; exact Nat.dvd_sub hg2 hg1
    have hg_odd : ¬ 2 ∣ g := fun h2g => by
      have : 2 ∣ 2 * k - 1 := h2g.trans hg1; omega
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hgd
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  obtain ⟨⟨a, ha1, ha3⟩, ⟨b, _, hb3⟩⟩ :=
    coprime_mul_eq_pow (r := 3) (by norm_num) (by omega) (by omega) hcop hfac
  have hab_diff : b ^ 3 = a ^ 3 + 2 := by omega
  have ha_lt_b : a < b := by
    by_contra hle
    have : b ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hb_ge : (a + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega : a + 1 ≤ b) 3
  nlinarith

/-- Exact radical decomposition `rad (d ^ 3 * m ^ 2) = d * radPrimeToD m d` when `Squarefree d`
(`1 ≤ d`, `1 ≤ m`). -/
theorem rad_d_cube_mul_m_sq {d m : ℕ} (hd1 : 1 ≤ d) (hsq_d : Squarefree d) (hm1 : 1 ≤ m) :
    rad (d ^ 3 * m ^ 2) = d * radPrimeToD m d := by
  have hpf_eq : (d ^ 3 * m ^ 2).primeFactors =
      d.primeFactors ∪ (m.primeFactors.filter fun p => ¬ p ∣ d) := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow d (by norm_num), Nat.primeFactors_pow m (by norm_num)]
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro (⟨hp, hpd, _⟩ | ⟨hp, hpm, _⟩)
      · exact Or.inl ⟨hp, hpd, by omega⟩
      · by_cases hpd : p ∣ d
        · exact Or.inl ⟨hp, hpd, by omega⟩
        · exact Or.inr ⟨⟨hp, hpm, by omega⟩, hpd⟩
    · rintro (⟨hp, hpd, _⟩ | ⟨⟨hp, hpm, _⟩, _⟩)
      · exact Or.inl ⟨hp, hpd, by omega⟩
      · exact Or.inr ⟨hp, hpm, by omega⟩
  have hdisj : Disjoint d.primeFactors (m.primeFactors.filter fun p => ¬ p ∣ d) := by
    rw [Finset.disjoint_left]
    intro p hpd hpm
    have hdvd : p ∣ d := (Nat.mem_primeFactors.mp hpd).2.1
    exact (Finset.mem_filter.mp hpm).2 hdvd
  unfold rad radPrimeToD
  rw [hpf_eq, Finset.prod_union hdisj]
  have hd_rad : d.primeFactors.prod id = d := rad_of_squarefree hsq_d
  rw [hd_rad]

/-- Non-vacuity of the restricted cofactor hypothesis: every `IsPowerful m` satisfies
`radPrimeToD m d ^ 3 ≤ rad m ^ 3 ≤ m ^ 2`. -/
theorem radPrimeToD_cubed_le_sq_of_isPowerful {m d : ℕ} (hm : IsPowerful m) :
    radPrimeToD m d ^ 3 ≤ rad m ^ 3 ∧ rad m ^ 3 ≤ m ^ 2 := by
  have hle_rad : radPrimeToD m d ≤ rad m := by
    unfold radPrimeToD rad
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  obtain ⟨u, v, hu1, hv1, _, hm_eq⟩ := (isPowerful_iff_exists_sq_mul_cube_squarefree m).mp hm
  have hrad_uv : rad m ≤ u * v := by
    have hpf : m.primeFactors = (u * v).primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow u (by norm_num), Nat.primeFactors_pow v (by norm_num),
        Nat.primeFactors_mul (by omega) (by omega)]
    have heq : rad m = rad (u * v) := by unfold rad; rw [hpf]
    rw [heq]
    exact (rad_dvd_and_le (Nat.mul_pos hu1 hv1)).2.2
  refine ⟨Nat.pow_le_pow_left hle_rad 3, ?_⟩
  calc
    rad m ^ 3 ≤ (u * v) ^ 3 := Nat.pow_le_pow_left hrad_uv 3
    _ = u ^ 3 * v ^ 3 := by ring
    _ ≤ u ^ 4 * v ^ 6 := Nat.mul_le_mul (Nat.pow_le_pow_right hu1 (by norm_num))
        (Nat.pow_le_pow_right hv1 (by norm_num))
    _ = m ^ 2 := by rw [hm_eq]; ring

/-- **Theorem 52 (`abc_restricted_radical_beats_reyssat`)**:
Whenever `IsPowerfulTriple n` has `n ^ 2 - 1 = d ^ 3 * m ^ 2` (`1 ≤ d`, `Squarefree d`, `1 ≤ m`)
with `radPrimeToD m d ^ 3 ≤ m ^ 2`, one has `rad (n * (n ^ 2 - 1)) ^ 12 < n ^ 14` (`q > 12 / 7`),
while Reyssat's all-time ABC quality record `(2, 3^10 * 109, 23^5)` (`rad = 15042`) satisfies
`(23 ^ 5) ^ 7 < 15042 ^ 12` (`q_Reyssat < 12 / 7 < q`). -/
theorem abc_restricted_radical_beats_reyssat {n d m : ℕ}
    (ht : IsPowerfulTriple n) (hd1 : 1 ≤ d) (hsq_d : Squarefree d) (hm1 : 1 ≤ m)
    (hn2_eq : n ^ 2 - 1 = d ^ 3 * m ^ 2)
    (hrest : radPrimeToD m d ^ 3 ≤ m ^ 2) :
    rad (n * (n ^ 2 - 1)) ^ 12 < n ^ 14 ∧
      2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
      (23 ^ 5) ^ 7 < 15042 ^ 12 := by
  obtain ⟨_, hn4, _, hcop_mn, hcop_np⟩ := powerfulTriple_basic ht
  obtain ⟨hn2_pos, hn2_lt, hn2_fac⟩ := sq_sub_one_pos_and_fac (by omega : 2 ≤ n)
  obtain ⟨a_n, b_n, han1, hbn1, _, hn_ab⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree n).mp ht.2.2.1
  have hrad_n2 : rad n ^ 2 ≤ n := by
    calc
      rad n ^ 2 ≤ rad n ^ 2 * b_n := Nat.le_mul_of_pos_right _ hbn1
      _ ≤ n := rad_sq_mul_le_of_sq_mul_cube han1 hbn1 hn_ab
  have hrad_out : rad (n ^ 2 - 1) ^ 3 ≤ n ^ 2 - 1 := by
    rw [hn2_eq, rad_d_cube_mul_m_sq hd1 hsq_d hm1]
    calc
      (d * radPrimeToD m d) ^ 3 = d ^ 3 * radPrimeToD m d ^ 3 := by ring
      _ ≤ d ^ 3 * m ^ 2 := Nat.mul_le_mul_left _ hrest
  have hcop_n_n2 : Nat.Coprime n (n ^ 2 - 1) := by
    rw [hn2_fac]; exact hcop_mn.symm.mul_right hcop_np
  have hrad_tot : rad (n * (n ^ 2 - 1)) = rad n * rad (n ^ 2 - 1) :=
    rad_mul_of_coprime (by omega) hn2_pos hcop_n_n2
  have h6 : rad (n * (n ^ 2 - 1)) ^ 6 < n ^ 7 := by
    have hsub_sq : (n ^ 2 - 1) ^ 2 < (n ^ 2) ^ 2 :=
      Nat.pow_lt_pow_left hn2_lt (by norm_num)
    calc
      rad (n * (n ^ 2 - 1)) ^ 6
          = (rad n ^ 2) ^ 3 * (rad (n ^ 2 - 1) ^ 3) ^ 2 := by rw [hrad_tot]; ring
      _ ≤ n ^ 3 * (n ^ 2 - 1) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hrad_n2 3) (Nat.pow_le_pow_left hrad_out 2)
      _ < n ^ 3 * (n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsub_sq (by positivity)
      _ = n ^ 7 := by ring
  have h12 : rad (n * (n ^ 2 - 1)) ^ 12 < n ^ 14 := by
    have hsq := Nat.pow_lt_pow_left h6 (by norm_num : 2 ≠ 0)
    calc
      rad (n * (n ^ 2 - 1)) ^ 12 = (rad (n * (n ^ 2 - 1)) ^ 6) ^ 2 := by ring
      _ < (n ^ 7) ^ 2 := hsq
      _ = n ^ 14 := by ring
  exact ⟨h12, by norm_num, by norm_num⟩

/-- **Theorem 53 (`abc_mth_power_middle_cutoff` — Non-Vacuous Both-Wing ABC Barrier)**:
For any powerful triple centered at an `m`-th power `n = z ^ m` (`1 ≤ m`),
`7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m) < (z ^ (2 * m)) ^ (m + 1)`. -/
theorem abc_mth_power_middle_cutoff {z m : ℕ} (hm1 : 1 ≤ m)
    (ht : IsPowerfulTriple (z ^ m)) :
    7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m) < (z ^ (2 * m)) ^ (m + 1) := by
  set n := z ^ m
  obtain ⟨_, hn4, hcop_mp, hcop_mn, hcop_np⟩ := powerfulTriple_basic ht
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl
    · dsimp [n] at hn4; rw [zero_pow (by omega)] at hn4; omega
    · simp [n] at hn4
  obtain ⟨hn2_pos, hn2_lt, hn2_fac⟩ := sq_sub_one_pos_and_fac (by omega : 2 ≤ n)
  obtain ⟨a_m, b_m, ham1, hbm1, hsq_m, hm_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree (n - 1)).mp ht.2.1
  obtain ⟨a_p, b_p, hap1, hbp1, hsq_p, hp_eq⟩ :=
    (isPowerful_iff_exists_sq_mul_cube_squarefree (n + 1)).mp ht.2.2.2
  obtain ⟨_, _, _, _, _, hd_ge7, _⟩ :=
    powerfulTriple_mod8_split ht hsq_m hsq_p hm_eq hp_eq
  have hn2_eq : z ^ (2 * m) = n ^ 2 := by
    dsimp [n]; rw [← pow_mul, mul_comm 2 m]
  have hrad_n : rad n ≤ z := by
    dsimp [n]
    rw [rad_pow hm1]
    exact (rad_dvd_and_le (by omega)).2.2
  have hrad_n2_7 : 7 * rad (n ^ 2 - 1) ^ 2 ≤ n ^ 2 - 1 := by
    have hrad_n2 : rad (n ^ 2 - 1) = rad (n - 1) * rad (n + 1) := by
      rw [hn2_fac, rad_mul_of_coprime (by omega) (by omega) hcop_mp]
    have hm_in := rad_sq_mul_le_of_sq_mul_cube ham1 hbm1 hm_eq
    have hp_in := rad_sq_mul_le_of_sq_mul_cube hap1 hbp1 hp_eq
    calc
      7 * rad (n ^ 2 - 1) ^ 2
          ≤ (b_m * b_p) * rad (n ^ 2 - 1) ^ 2 := Nat.mul_le_mul_right _ hd_ge7
      _ = (rad (n - 1) ^ 2 * b_m) * (rad (n + 1) ^ 2 * b_p) := by rw [hrad_n2]; ring
      _ ≤ (n - 1) * (n + 1) := Nat.mul_le_mul hm_in hp_in
      _ = n ^ 2 - 1 := hn2_fac.symm
  have hcop_n_n2 : Nat.Coprime n (n ^ 2 - 1) := by
    rw [hn2_fac]; exact hcop_mn.symm.mul_right hcop_np
  have hrad_tot : rad (n * (n ^ 2 - 1)) = rad n * rad (n ^ 2 - 1) :=
    rad_mul_of_coprime (by omega) hn2_pos hcop_n_n2
  have hbase_lt : 7 * rad (n * (n ^ 2 - 1)) ^ 2 < z ^ 2 * n ^ 2 := by
    calc
      7 * rad (n * (n ^ 2 - 1)) ^ 2
          = rad n ^ 2 * (7 * rad (n ^ 2 - 1) ^ 2) := by rw [hrad_tot]; ring
      _ ≤ z ^ 2 * (n ^ 2 - 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hrad_n 2) hrad_n2_7
      _ < z ^ 2 * n ^ 2 := Nat.mul_lt_mul_of_pos_left hn2_lt (by positivity)
  have hpow_m := Nat.pow_lt_pow_left hbase_lt (by omega : m ≠ 0)
  set R := rad (n * (n ^ 2 - 1))
  set N2 := n ^ 2
  have hzm_sq : (z ^ 2) ^ m = N2 := by
    dsimp [N2, n]; rw [← pow_mul, mul_comm 2 m, pow_mul]
  have hrad_lhs : rad (n * (z ^ (2 * m) - 1)) = R := by
    dsimp [R]; rw [hn2_eq]
  calc
    7 ^ m * rad (n * (z ^ (2 * m) - 1)) ^ (2 * m)
        = 7 ^ m * R ^ (2 * m) := by rw [hrad_lhs]
    _ = (7 * R ^ 2) ^ m := by rw [mul_pow, pow_mul]
    _ < (z ^ 2 * N2) ^ m := hpow_m
    _ = N2 * N2 ^ m := by rw [mul_pow, hzm_sq]
    _ = N2 ^ (m + 1) := (pow_succ' N2 m).symm
    _ = (z ^ (2 * m)) ^ (m + 1) := by dsimp [N2]; rw [hn2_eq]

/-- **Corollary 54 (`abc_fifth_power_middle_beats_reyssat`)**:
For EVERY `m ≥ 5`, any `m`-th power middle `IsPowerfulTriple (z ^ m)` satisfies
`rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5 < (z ^ (2 * m)) ^ 3` (`q(A, B, C) > 5 / 3`) unconditionally
across both wings, exceeding Reyssat's all-time ABC record (`(23 ^ 5) ^ 3 < 15042 ^ 5`). -/
theorem abc_fifth_power_middle_beats_reyssat {z m : ℕ} (hm5 : 5 ≤ m)
    (ht : IsPowerfulTriple (z ^ m)) :
    rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5 < (z ^ (2 * m)) ^ 3 ∧
      (23 ^ 5) ^ 3 < 15042 ^ 5 := by
  have hcut := abc_mth_power_middle_cutoff (by omega : 1 ≤ m) ht
  set R := rad (z ^ m * (z ^ (2 * m) - 1))
  set C := z ^ (2 * m)
  obtain ⟨_, hn4, _, _, _⟩ := powerfulTriple_basic ht
  have hz_pos : 1 ≤ z := by
    by_contra hz0
    have : z = 0 := Nat.eq_zero_of_not_pos hz0
    subst this
    rw [zero_pow (by omega)] at hn4
    omega
  have hC_pos : 1 ≤ C := Nat.one_le_pow (2 * m) z hz_pos
  have h7_pos : 1 ≤ 7 ^ m := Nat.one_le_pow m 7 (by norm_num)
  have hR_2m_lt : R ^ (2 * m) < C ^ (m + 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h7_pos) hcut
  have hR_10m : R ^ (10 * m) < C ^ (6 * m) := by
    have hpow5 := Nat.pow_lt_pow_left hR_2m_lt (by norm_num : 5 ≠ 0)
    have hle_exp : 5 * (m + 1) ≤ 6 * m := by omega
    calc
      R ^ (10 * m) = (R ^ (2 * m)) ^ 5 := by rw [← pow_mul]; ring_nf
      _ < (C ^ (m + 1)) ^ 5 := hpow5
      _ = C ^ (5 * (m + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ C ^ (6 * m) := Nat.pow_le_pow_right hC_pos hle_exp
  have hR5_lt : R ^ 5 < C ^ 3 := by
    by_contra hge
    have hle : C ^ 3 ≤ R ^ 5 := by omega
    have hpow2m := Nat.pow_le_pow_left hle (2 * m)
    have h1 : (C ^ 3) ^ (2 * m) = C ^ (6 * m) := by rw [← pow_mul]; ring_nf
    have h2 : (R ^ 5) ^ (2 * m) = R ^ (10 * m) := by rw [← pow_mul]; ring_nf
    rw [h1, h2] at hpow2m
    omega
  exact ⟨hR5_lt, by norm_num⟩

/-! ## 3. Results 56–61: Local Hensel Stabilization at `p ^ 2` & Sieve Density Milestones -/

/-- Boolean test for whether `x : ℕ` avoids `v_p = 1` (`¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x)`). -/
def isLocalNonVpOne (p x : ℕ) : Bool :=
  (x % p != 0) || (x % (p ^ 2) == 0)

/-- For `k ≥ 2` and `p ≥ 2`, keep residues `r` mod `p ^ k` if no least nonnegative representative
of `r - 1, r, r + 1` is divisible by `p` but not `p²`. For `k ≥ 2` and `p = 0` the finset is empty. -/
def localAdmissible (p k : ℕ) : Finset (ZMod (p ^ k)) :=
  if h : p ^ k = 0 then ∅
  else
    letI : NeZero (p ^ k) := ⟨h⟩
    Finset.univ.filter fun r : ZMod (p ^ k) =>
      isLocalNonVpOne p ((r - 1).val) &&
        isLocalNonVpOne p r.val &&
        isLocalNonVpOne p ((r + 1).val)

/-- Integer predicate matching `isLocalNonVpOne` on `ℕ`: `x % p ≠ 0 ∨ x % (p ^ 2) = 0`, which is
invariant modulo `p ^ 2`. -/
theorem isLocalNonVpOne_iff {p x : ℕ} :
    isLocalNonVpOne p x = true ↔ ¬ (p ∣ x ∧ ¬ p ^ 2 ∣ x) := by
  simp only [isLocalNonVpOne, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro (hnp | hp2) ⟨hd1, hnd2⟩
    · exact hnp (Nat.mod_eq_zero_of_dvd hd1)
    · exact hnd2 (Nat.dvd_of_mod_eq_zero hp2)
  · intro h
    by_cases hd1 : p ∣ x
    · right
      have hd2 : p ^ 2 ∣ x := Classical.not_not.mp fun hnd2 => h ⟨hd1, hnd2⟩
      exact Nat.mod_eq_zero_of_dvd hd2
    · left
      intro hm0
      exact hd1 (Nat.dvd_of_mod_eq_zero hm0)

/-- Modulo-`p^2` invariance of `isLocalNonVpOne p`. -/
theorem isLocalNonVpOne_mod_sq (p x : ℕ) :
    isLocalNonVpOne p (x % (p ^ 2)) = isLocalNonVpOne p x := by
  have hdvd_p : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  simp only [isLocalNonVpOne, Nat.mod_mod_of_dvd x hdvd_p, Nat.mod_mod]

/-- **Equivalence with Positive Integer Lifts (`mem_localAdmissible_iff_exists_lift`)**:
For any prime `p`, `2 ≤ k`, and `r : ZMod (p ^ k)`, `r ∈ localAdmissible p k` iff `r` lifts to a
positive integer `N ≥ 1` (`(N : ZMod (p ^ k)) = r`) such that none of `N - 1, N, N + 1` has
`v_p = 1`. -/
theorem mem_localAdmissible_iff_exists_lift {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k)
    (r : ZMod (p ^ k)) :
    r ∈ localAdmissible p k ↔
      ∃ N : ℕ, 1 ≤ N ∧ (N : ZMod (p ^ k)) = r ∧
        ¬ (p ∣ N - 1 ∧ ¬ p ^ 2 ∣ N - 1) ∧
        ¬ (p ∣ N ∧ ¬ p ^ 2 ∣ N) ∧
        ¬ (p ∣ N + 1 ∧ ¬ p ^ 2 ∣ N + 1) := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have : NeZero (p ^ k) := ⟨hpk0⟩
  have hp2_pk : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk
  unfold localAdmissible
  simp only [hpk0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  have hcong_loc : ∀ {a b : ℕ}, (a : ZMod (p ^ k)) = (b : ZMod (p ^ k)) →
      isLocalNonVpOne p a = isLocalNonVpOne p b := by
    intro a b hab
    have hmeq_pk : a ≡ b [MOD p ^ k] := (ZMod.natCast_eq_natCast_iff a b (p ^ k)).mp hab
    have hmeq_p2 : a % (p ^ 2) = b % (p ^ 2) := hmeq_pk.of_dvd hp2_pk
    rw [← isLocalNonVpOne_mod_sq p a, ← isLocalNonVpOne_mod_sq p b, hmeq_p2]
  constructor
  · rintro ⟨⟨hm1, h0⟩, hp1⟩
    set N := r.val + p ^ k
    have hpk_pos : 1 ≤ p ^ k := Nat.pos_of_ne_zero hpk0
    have hN1 : 1 ≤ N := by omega
    have hN_cast : (N : ZMod (p ^ k)) = r := by
      simp [N]
    have hNm1_cast : ((N - 1 : ℕ) : ZMod (p ^ k)) = ((r - 1).val : ZMod (p ^ k)) := by
      rw [Nat.cast_sub hN1, hN_cast, Nat.cast_one, ZMod.natCast_zmod_val]
    have hN0_cast : (N : ZMod (p ^ k)) = (r.val : ZMod (p ^ k)) := by
      rw [hN_cast, ZMod.natCast_zmod_val]
    have hNp1_cast : ((N + 1 : ℕ) : ZMod (p ^ k)) = ((r + 1).val : ZMod (p ^ k)) := by
      rw [Nat.cast_add, hN_cast, Nat.cast_one, ZMod.natCast_zmod_val]
    refine ⟨N, hN1, hN_cast, ?_, ?_, ?_⟩
    · exact isLocalNonVpOne_iff.mp ((hcong_loc hNm1_cast).trans hm1)
    · exact isLocalNonVpOne_iff.mp ((hcong_loc hN0_cast).trans h0)
    · exact isLocalNonVpOne_iff.mp ((hcong_loc hNp1_cast).trans hp1)
  · rintro ⟨N, hN1, hN_cast, hm1, h0, hp1⟩
    have hNm1_cast : ((r - 1).val : ZMod (p ^ k)) = ((N - 1 : ℕ) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, Nat.cast_sub hN1, hN_cast, Nat.cast_one]
    have hN0_cast : (r.val : ZMod (p ^ k)) = (N : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, hN_cast]
    have hNp1_cast : ((r + 1).val : ZMod (p ^ k)) = ((N + 1 : ℕ) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, Nat.cast_add, hN_cast, Nat.cast_one]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (hcong_loc hNm1_cast).trans (isLocalNonVpOne_iff.mpr hm1)
    · exact (hcong_loc hN0_cast).trans (isLocalNonVpOne_iff.mpr h0)
    · exact (hcong_loc hNp1_cast).trans (isLocalNonVpOne_iff.mpr hp1)

/-- Range-level mod-`p^2` admissibility predicate on `x : ℕ`: none of `x + p^2 - 1, x, x + 1` has
`v_p = 1`. -/
def isRangeAdmissible (p x : ℕ) : Bool :=
  isLocalNonVpOne p (x + p ^ 2 - 1) &&
    isLocalNonVpOne p x &&
    isLocalNonVpOne p (x + 1)

/-- Exact falsity characterization of `isLocalNonVpOne`. -/
theorem isLocalNonVpOne_eq_false_iff {p x : ℕ} :
    isLocalNonVpOne p x = false ↔ x % p = 0 ∧ x % (p ^ 2) ≠ 0 := by
  unfold isLocalNonVpOne
  cases hp : x % p == 0 <;> cases hp2 : x % (p ^ 2) == 0 <;>
    simp_all [beq_iff_eq]

/-- Exact falsity characterization of `isRangeAdmissible`. -/
theorem isRangeAdmissible_eq_false_iff {p x : ℕ} :
    isRangeAdmissible p x = false ↔
      ((x + p ^ 2 - 1) % p = 0 ∧ (x + p ^ 2 - 1) % (p ^ 2) ≠ 0) ∨
      (x % p = 0 ∧ x % (p ^ 2) ≠ 0) ∨
      ((x + 1) % p = 0 ∧ (x + 1) % (p ^ 2) ≠ 0) := by
  unfold isRangeAdmissible
  rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff,
    isLocalNonVpOne_eq_false_iff, isLocalNonVpOne_eq_false_iff,
    isLocalNonVpOne_eq_false_iff, or_assoc]

/-- `isRangeAdmissible p` depends only on `x % (p ^ 2)` (`2 ≤ p`). -/
theorem isRangeAdmissible_mod_sq {p : ℕ} (hp2 : 2 ≤ p) (x : ℕ) :
    isRangeAdmissible p (x % (p ^ 2)) = isRangeAdmissible p x := by
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hm1 : (x % (p ^ 2) + p ^ 2 - 1) % (p ^ 2) = (x + p ^ 2 - 1) % (p ^ 2) := by
    have h1 : x % (p ^ 2) + p ^ 2 - 1 = x % (p ^ 2) + (p ^ 2 - 1) :=
      Nat.add_sub_assoc (by omega) _
    have h2 : x + p ^ 2 - 1 = x + (p ^ 2 - 1) := Nat.add_sub_assoc (by omega) _
    rw [h1, h2, Nat.mod_add_mod]
  have hp1 : (x % (p ^ 2) + 1) % (p ^ 2) = (x + 1) % (p ^ 2) := Nat.mod_add_mod x (p ^ 2) 1
  unfold isRangeAdmissible
  rw [← isLocalNonVpOne_mod_sq p (x % (p ^ 2) + p ^ 2 - 1),
    ← isLocalNonVpOne_mod_sq p (x + p ^ 2 - 1), hm1,
    isLocalNonVpOne_mod_sq p x,
    ← isLocalNonVpOne_mod_sq p (x % (p ^ 2) + 1),
    ← isLocalNonVpOne_mod_sq p (x + 1), hp1]

/-- Exact bijection between `localAdmissible p k` and `(Finset.range (p ^ k)).filter (isRangeAdmissible p)`
whenever `2 ≤ p` and `2 ≤ k`. -/
theorem card_localAdmissible_eq_range_filter {p k : ℕ} (hp2 : 2 ≤ p) (hk : 2 ≤ k) :
    (localAdmissible p k).card =
      ((Finset.range (p ^ k)).filter fun x => isRangeAdmissible p x).card := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k (by omega)
  have : NeZero (p ^ k) := ⟨hpk0⟩
  have hp2_pk : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hpk_ge4 : 4 ≤ p ^ k :=
    le_trans hp2_ge4 (Nat.pow_le_pow_right (by omega) hk)
  unfold localAdmissible
  simp only [hpk0, ↓reduceDIte]
  have hequiv : ∀ r : ZMod (p ^ k),
      (isLocalNonVpOne p ((r - 1).val) && isLocalNonVpOne p r.val &&
        isLocalNonVpOne p ((r + 1).val)) = isRangeAdmissible p r.val := by
    intro r
    have hm1_cast : (((r - 1).val : ℕ) : ZMod (p ^ k)) =
        ((r.val + p ^ k - 1 : ℕ) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, Nat.cast_sub (by omega : 1 ≤ r.val + p ^ k),
        Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, Nat.cast_one]
    have hm1_meq : (r - 1).val ≡ r.val + p ^ k - 1 [MOD p ^ k] :=
      (ZMod.natCast_eq_natCast_iff _ _ (p ^ k)).mp hm1_cast
    have hm1_p2 : (r - 1).val % (p ^ 2) = (r.val + p ^ 2 - 1) % (p ^ 2) := by
      have h1 : (r - 1).val % (p ^ 2) = (r.val + p ^ k - 1) % (p ^ 2) := hm1_meq.of_dvd hp2_pk
      rw [h1]
      rcases hp2_pk with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hq; omega
      have hsplit : r.val + p ^ k - 1 = (r.val + p ^ 2 - 1) + p ^ 2 * (q - 1) := by
        have hpk_split : p ^ k = p ^ 2 + p ^ 2 * (q - 1) := by
          calc
            p ^ k = p ^ 2 * (1 + (q - 1)) := by rw [hq]; congr 1; omega
            _ = p ^ 2 + p ^ 2 * (q - 1) := by ring
        omega
      rw [hsplit, Nat.add_mul_mod_self_left]
    have hp1_cast : (((r + 1).val : ℕ) : ZMod (p ^ k)) =
        ((r.val + 1 : ℕ) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    have hp1_meq : (r + 1).val ≡ r.val + 1 [MOD p ^ k] :=
      (ZMod.natCast_eq_natCast_iff _ _ (p ^ k)).mp hp1_cast
    have hp1_p2 : (r + 1).val % (p ^ 2) = (r.val + 1) % (p ^ 2) := hp1_meq.of_dvd hp2_pk
    unfold isRangeAdmissible
    rw [← isLocalNonVpOne_mod_sq p ((r - 1).val),
      ← isLocalNonVpOne_mod_sq p (r.val + p ^ 2 - 1), hm1_p2,
      ← isLocalNonVpOne_mod_sq p ((r + 1).val),
      ← isLocalNonVpOne_mod_sq p (r.val + 1), hp1_p2]
  refine Finset.card_bij (fun (r : ZMod (p ^ k)) _ => r.val) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_filter, Finset.mem_range, ← hequiv r]
    exact ⟨ZMod.val_lt r, hr.2⟩
  · intro r₁ _ r₂ _ heq
    exact ZMod.val_injective (p ^ k) heq
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨(x : ZMod (p ^ k)), ?_, ZMod.val_natCast_of_lt hx.1⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hequiv, ZMod.val_natCast_of_lt hx.1]
    exact hx.2

/-- **Universal Hensel Fiber Stabilization (`hensel_stabilization_all_k`)**:
For every integer `p ≥ 2` and every `k ≥ 2`,
`(localAdmissible p k).card = (localAdmissible p 2).card * p ^ (k - 2)`. -/
theorem hensel_stabilization_all_k {p k : ℕ} (hp2 : 2 ≤ p) (hk : 2 ≤ k) :
    (localAdmissible p k).card = (localAdmissible p 2).card * p ^ (k - 2) := by
  rw [card_localAdmissible_eq_range_filter hp2 hk,
    card_localAdmissible_eq_range_filter hp2 (le_refl 2)]
  set S2 := (Finset.range (p ^ 2)).filter fun x => isRangeAdmissible p x
  set Q := Finset.range (p ^ (k - 2))
  have hpk_eq : p ^ k = p ^ 2 * p ^ (k - 2) := by
    have : k = 2 + (k - 2) := by omega
    conv_lhs => rw [this, pow_add]
  have hbij : ((Finset.range (p ^ k)).filter fun x => isRangeAdmissible p x).card =
      (S2 ×ˢ Q).card := by
    refine Finset.card_bij (fun x _ => (x % (p ^ 2), x / (p ^ 2))) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_product]
      have hp2_pos : 0 < p ^ 2 := by positivity
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hp2_pos), ?_⟩,
        Finset.mem_range.mpr ?_⟩
      · rw [isRangeAdmissible_mod_sq hp2 x]; exact hx.2
      · exact (Nat.div_lt_iff_lt_mul hp2_pos).mpr (by rw [mul_comm, ← hpk_eq]; exact hx.1)
    · intro x₁ _ x₂ _ heq
      rw [Prod.mk.injEq] at heq
      have h1 := Nat.mod_add_div x₁ (p ^ 2)
      have h2 := Nat.mod_add_div x₂ (p ^ 2)
      rw [← h1, ← h2, heq.1, heq.2]
    · rintro ⟨rem, q⟩ hmem
      rw [Finset.mem_product] at hmem
      rcases hmem with ⟨hrem, hq⟩
      rw [Finset.mem_filter, Finset.mem_range] at hrem
      rw [Finset.mem_range] at hq
      refine ⟨rem + p ^ 2 * q, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by rw [hpk_eq]; nlinarith, ?_⟩
        rw [← isRangeAdmissible_mod_sq hp2 (rem + p ^ 2 * q),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem.1]
        exact hrem.2
      · ext
        · dsimp
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem.1]
        · dsimp
          rw [Nat.add_mul_div_left rem q (by positivity), Nat.div_eq_of_lt hrem.1, zero_add]
  rw [hbij, Finset.card_product, Finset.card_range]

/-- **Lemma 58 (`hensel_local_count_two` — Complete `p = 2` Hensel Law for All `k ≥ 2`)**:
For all `k ≥ 2`, `(localAdmissible 2 k).card = 2 ^ (k - 2)`, so `A(2^k) / 2^k = 1 / 4`. -/
theorem hensel_local_count_two {k : ℕ} (hk : 2 ≤ k) :
    (localAdmissible 2 k).card = 2 ^ (k - 2) ∧
      4 * (localAdmissible 2 k).card = 2 ^ k := by
  have hbase : (localAdmissible 2 2).card = 1 := by
    rw [card_localAdmissible_eq_range_filter (by norm_num) (le_refl 2)]
    decide
  have hstab := hensel_stabilization_all_k (p := 2) (by norm_num) hk
  rw [hbase, one_mul] at hstab
  refine ⟨hstab, ?_⟩
  rw [hstab]
  have : k = 2 + (k - 2) := by omega
  conv_rhs => rw [this, pow_add]
  ring

/-- Base `p ^ 2` count for every odd prime `p ≥ 3`: `(localAdmissible p 2).card = p ^ 2 - 3 * p + 3`
and `3 ≤ p ^ 2 - 3 * p + 3`. -/
theorem hensel_local_count_odd_prime_sq {p : ℕ} (_hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (localAdmissible p 2).card = p ^ 2 - 3 * p + 3 ∧ 3 ≤ p ^ 2 - 3 * p + 3 := by
  have hmin3 : 3 ≤ p ^ 2 - 3 * p + 3 := by
    have h3p : 3 * p ≤ p ^ 2 := by nlinarith
    omega
  rw [card_localAdmissible_eq_range_filter (by omega : 2 ≤ p) (le_refl 2)]
  set U := Finset.range (p ^ 2)
  set G := U.filter fun x => isRangeAdmissible p x = true
  set B := U.filter fun x => ¬ (isRangeAdmissible p x = true)
  have hsum : G.card + B.card = p ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := U) (fun x => isRangeAdmissible p x = true)
    simpa [U, G, B] using h
  set I := Finset.Ico 1 p
  set F₀ := I.image fun c => c * p
  set F₁ := I.image fun c => c * p + 1
  set Fm1 := I.image fun c => c * p - 1
  have hcard_F0 : F₀.card = p - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp [I]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) hab
  have hcard_F1 : F₁.card = p - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp [I]
    · intro a _ b _ hab
      dsimp only at hab
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : a * p = b * p)
  have hcard_Fm1 : Fm1.card = p - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp [I]
    · intro a ha b hb hab
      dsimp only at hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have hap : 1 ≤ a * p := Nat.mul_pos ha.1 (by omega)
      have hbp : 1 ≤ b * p := Nat.mul_pos hb.1 (by omega)
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega : a * p = b * p)
  have hmod_F0 : ∀ x ∈ F₀, x % p = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    exact Nat.mul_mod_left c p
  have hmod_F1 : ∀ x ∈ F₁, x % p = 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hmod_Fm1 : ∀ x ∈ Fm1, x % p = p - 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    rw [Finset.mem_Ico] at hc
    have hsplit : c * p - 1 = (p - 1) + p * (c - 1) := by
      have : c * p = p + p * (c - 1) := by
        calc
          c * p = (1 + (c - 1)) * p := by congr 1; omega
          _ = p + p * (c - 1) := by ring
      omega
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  have hdisj_01 : Disjoint F₀ F₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have h0 := hmod_F0 x hx0
    have h1 := hmod_F1 x hx1
    omega
  have hdisj_01_m1 : Disjoint (F₀ ∪ F₁) Fm1 := by
    rw [Finset.disjoint_left]
    intro x hx01 hxm1
    have hm1 := hmod_Fm1 x hxm1
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · have h0 := hmod_F0 x hx0; omega
    · have h1 := hmod_F1 x hx1; omega
  have hB_eq : B = (F₀ ∪ F₁) ∪ Fm1 := by
    ext x
    simp only [B, U, Finset.mem_filter, Finset.mem_range, Bool.not_eq_true,
      isRangeAdmissible_eq_false_iff, Finset.mem_union]
    constructor
    · rintro ⟨hx_lt, hbad_m1 | hbad_0 | hbad_p1⟩
      · rcases hbad_m1 with ⟨hmod_p, _⟩
        by_cases hx0 : x = 0
        · exfalso
          subst hx0
          simp only [zero_add] at hmod_p
          have hp2_sub : p ^ 2 - 1 = (p - 1) + p * (p - 1) := by
            have : p ^ 2 = p + p * (p - 1) := by
              calc
                p ^ 2 = p * (1 + (p - 1)) := by rw [sq]; congr 1; omega
                _ = p + p * (p - 1) := by ring
            omega
          rw [hp2_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod_p
          omega
        · left; right
          have hxp2_mod : (x + p ^ 2 - 1) % (p ^ 2) = x - 1 := by
            have hlt_xm1 : x - 1 < p ^ 2 := by omega
            have hrew : x + p ^ 2 - 1 = (x - 1) + p ^ 2 := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_xm1]
          have hxm1_p : (x - 1) % p = 0 := by
            have hd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
            rw [← hxp2_mod, Nat.mod_mod_of_dvd _ hd]
            exact hmod_p
          rcases Nat.dvd_of_mod_eq_zero hxm1_p with ⟨c, hc⟩
          rw [mul_comm] at hc
          have hc1 : 1 ≤ c := by
            by_contra hc0; have : c = 0 := Nat.eq_zero_of_not_pos hc0
            rw [this, zero_mul] at hc; omega
          have hc_lt : c < p := by
            by_contra hge
            have hpc_ge : p ^ 2 ≤ c * p := by
              rw [sq]; exact Nat.mul_le_mul_right p (by omega : p ≤ c)
            omega
          exact Finset.mem_image.mpr ⟨c, Finset.mem_Ico.mpr ⟨hc1, hc_lt⟩, by omega⟩
      · rcases hbad_0 with ⟨hmod_p, hmod_p2⟩
        left; left
        rcases Nat.dvd_of_mod_eq_zero hmod_p with ⟨c, rfl⟩
        have hc1 : 1 ≤ c := by
          by_contra hc0; have : c = 0 := Nat.eq_zero_of_not_pos hc0
          subst this; simp at hmod_p2
        have hc_lt : c < p := by nlinarith
        exact Finset.mem_image.mpr ⟨c, Finset.mem_Ico.mpr ⟨hc1, hc_lt⟩, by ring⟩
      · rcases hbad_p1 with ⟨hmod_p, hmod_p2⟩
        right
        rcases Nat.dvd_of_mod_eq_zero hmod_p with ⟨c, hc⟩
        rw [mul_comm] at hc
        have hc1 : 1 ≤ c := by
          by_contra hc0; have : c = 0 := Nat.eq_zero_of_not_pos hc0
          rw [this, zero_mul] at hc; omega
        have hc_lt : c < p := by
          by_contra hc_ge
          have hce : c = p := by nlinarith
          rw [hce, ← sq] at hc
          rw [hc, Nat.mod_self] at hmod_p2
          exact hmod_p2 rfl
        exact Finset.mem_image.mpr ⟨c, Finset.mem_Ico.mpr ⟨hc1, hc_lt⟩, by omega⟩
    · intro hmem
      rcases hmem with (hx0 | hx1) | hxm1
      · rcases Finset.mem_image.mp hx0 with ⟨c, hc, rfl⟩
        rw [Finset.mem_Ico] at hc
        have hcp_lt_p2 : c * p < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_right hc.2 (by omega)
        have hcp_ne0 : c * p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        refine ⟨hcp_lt_p2, Or.inr (Or.inl ⟨Nat.mul_mod_left c p, ?_⟩)⟩
        rw [Nat.mod_eq_of_lt hcp_lt_p2]
        exact hcp_ne0
      · rcases Finset.mem_image.mp hx1 with ⟨c, hc, rfl⟩
        rw [Finset.mem_Ico] at hc
        have hcp_lt_p2 : c * p < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_right hc.2 (by omega)
        have hcp1_lt_p2 : c * p + 1 < p ^ 2 := by
          have hc_le : c ≤ p - 1 := by omega
          have hle : c * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hc_le
          zify [show 1 ≤ p by omega] at hle
          nlinarith
        have hcp_ne0 : c * p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        refine ⟨hcp1_lt_p2, Or.inl ?_⟩
        have hrew : c * p + 1 + p ^ 2 - 1 = c * p + p ^ 2 := by omega
        rw [hrew, sq, Nat.add_mul_mod_self_left, ← sq, Nat.add_mod_right,
          Nat.mod_eq_of_lt hcp_lt_p2]
        exact ⟨Nat.mul_mod_left c p, hcp_ne0⟩
      · rcases Finset.mem_image.mp hxm1 with ⟨c, hc, rfl⟩
        rw [Finset.mem_Ico] at hc
        have hcp_pos : 1 ≤ c * p := Nat.mul_pos hc.1 (by omega)
        have hcp_lt_p2 : c * p < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_right hc.2 (by omega)
        have hcp_ne0 : c * p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        refine ⟨by omega, Or.inr (Or.inr ?_)⟩
        rw [Nat.sub_add_cancel hcp_pos, Nat.mod_eq_of_lt hcp_lt_p2]
        exact ⟨Nat.mul_mod_left c p, hcp_ne0⟩
  have hB_card : B.card = 3 * (p - 1) := by
    rw [hB_eq, Finset.card_union_of_disjoint hdisj_01_m1,
      Finset.card_union_of_disjoint hdisj_01, hcard_F0, hcard_F1, hcard_Fm1]
    ring
  have h3p_le : 3 * p ≤ p ^ 2 := by nlinarith
  exact ⟨by omega, hmin3⟩

/-- **Theorem 59 (`hensel_local_count_odd_prime` — Complete Odd-Prime Hensel Stabilization)**:
For EVERY odd prime `p` (`Nat.Prime p`, `3 ≤ p`) and EVERY `k ≥ 2`,
`(localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ (k - 2)`,
`3 ≤ p ^ 2 - 3 * p + 3` (profinite non-emptiness), and
`p ^ 2 * (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ k`
(density `A(p^k) / p^k = (p^2 - 3p + 3) / p^2` strictly constant across all `k ≥ 2`). -/
theorem hensel_local_count_odd_prime {p k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hk : 2 ≤ k) :
    (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ (k - 2) ∧
      3 ≤ p ^ 2 - 3 * p + 3 ∧
      p ^ 2 * (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ k := by
  obtain ⟨hbase, hmin3⟩ := hensel_local_count_odd_prime_sq hp hp3
  have hstab := hensel_stabilization_all_k (by omega : 2 ≤ p) hk
  rw [hbase] at hstab
  refine ⟨hstab, hmin3, ?_⟩
  rw [hstab]
  have hk_split : p ^ 2 * p ^ (k - 2) = p ^ k := by
    have : k = 2 + (k - 2) := by omega
    conv_rhs => rw [this, pow_add]
  calc
    p ^ 2 * ((p ^ 2 - 3 * p + 3) * p ^ (k - 2))
        = (p ^ 2 - 3 * p + 3) * (p ^ 2 * p ^ (k - 2)) := by ring
    _ = (p ^ 2 - 3 * p + 3) * p ^ k := by rw [hk_split]

/-- Exact rational local factor `(p^2 - 3p + 3) / p^2` for odd primes `p ≥ 3`. -/
def oddLocalDensity (p : ℕ) : ℚ :=
  ((p ^ 2 - 3 * p + 3 : ℕ) : ℚ) / ((p : ℚ) ^ 2)

/-- Exact CRT sieve density milestones `δ(3) = 1/12`, `δ(5) = 13/300`, `δ(7) = 403/14700`
(companion paper, Lemma 60, verified in `ℚ` via `norm_num`). -/
theorem sieve_density_milestones :
    (1 / 4 : ℚ) * oddLocalDensity 3 = 1 / 12 ∧
      (1 / 4 : ℚ) * oddLocalDensity 3 * oddLocalDensity 5 = 13 / 300 ∧
      (1 / 4 : ℚ) * oddLocalDensity 3 * oddLocalDensity 5 * oddLocalDensity 7 = 403 / 14700 := by
  unfold oddLocalDensity
  norm_num

/-- Leaf factor `(p^2 - 3p + 3, p^2)` for odd primes `3 ≤ p ≤ 997`, or `(1, 1)` otherwise. -/
def crtLeaf (p : ℕ) : ℕ × ℕ :=
  if (p ≤ 997) && checkOddPrime p 1 then
    (p * p - 3 * p + 3, p * p)
  else (1, 1)

/-- Balanced binary product tree of depth `d` over the `2 ^ d` integers of the parity of `lo`
`lo, lo + 2, ..., lo + 2 * (2 ^ d - 1)` (expression height `9` for `d = 9`, keeping WHNF stack
depth `< 160` inside `by decide`). -/
def crtTree : ℕ → ℕ → ℕ × ℕ
  | 0, p => crtLeaf p
  | d + 1, lo =>
    let l := crtTree d lo
    let r := crtTree d (lo + 2 ^ (d + 1))
    (l.1 * r.1, l.2 * r.2)

/-- Exact `(numerator, denominator)` pair representing `δ(997)` (`d = 9` covers all `512` odd
integers `3, 5, ..., 1025`, hitting every odd prime `3 ≤ p ≤ 997` once). -/
def crtDensity997NumDen : ℕ × ℕ :=
  let (num, den) := crtTree 9 3
  (num, 4 * den)

/-- **Theorem 61 (`sieve_density_997`)**:
Exact pure-kernel verification (`by decide`, zero `native_decide`) that at `P = 997`, the
CRT density `δ(997) = num / den` satisfies `den / num = 818` (`⌊1 / δ(997)⌋ = 818`, hence
`δ(997) < 1 / 800`). -/
theorem sieve_density_997 :
    let (num, den) := crtDensity997NumDen
    0 < num ∧ den / num = 818 ∧ 800 * num < den := by
  decide

/-! ## 4. Non-Existence Formulations & Pure `Finset` CRT Sieve Density at `P = 997` -/

/-- No fourth power `z ^ 4 ≤ 10 ^ 12` is the middle of a powerful triple (combining squared-powerful
descent with the unconditional in-kernel two-wing scan up to `10 ^ 6`). -/
theorem no_fourth_power_powerfulTriple_le_trillion {z : ℕ} (hle : z ^ 4 ≤ 10 ^ 12) :
    ¬ IsPowerfulTriple (z ^ 4) :=
  fun ht => absurd (fourth_power_middle_gt_trillion ht).2 (not_lt.mpr hle)

/-- Global radical slack ABC cutoff in non-existence form: no natural number `n` satisfying
`n ^ 6 ≤ 196 * rad (n * (n ^ 2 - 1)) ^ 4` is the middle of a powerful triple. -/
theorem no_powerfulTriple_violating_abc_global_slack {n : ℕ}
    (hle : n ^ 6 ≤ 196 * rad (n * (n ^ 2 - 1)) ^ 4) :
    ¬ IsPowerfulTriple n :=
  fun ht => absurd (abc_global_radical_slack ht) (not_lt.mpr hle)

/-- Restricted-radical cofactor ABC cutoff in non-existence form: if `1 ≤ d`, `Squarefree d`,
`1 ≤ m`, `n ^ 2 - 1 = d ^ 3 * m ^ 2`, `radPrimeToD m d ^ 3 ≤ m ^ 2`, and
`n ^ 14 ≤ rad (n * (n ^ 2 - 1)) ^ 12`, then `n` is not the middle of a powerful triple. -/
theorem no_powerfulTriple_violating_abc_restricted_reyssat {n d m : ℕ}
    (hd1 : 1 ≤ d) (hsq_d : Squarefree d) (hm1 : 1 ≤ m)
    (hn2_eq : n ^ 2 - 1 = d ^ 3 * m ^ 2)
    (hrest : radPrimeToD m d ^ 3 ≤ m ^ 2)
    (hle : n ^ 14 ≤ rad (n * (n ^ 2 - 1)) ^ 12) :
    ¬ IsPowerfulTriple n :=
  fun ht => absurd (abc_restricted_radical_beats_reyssat ht hd1 hsq_d hm1 hn2_eq hrest).1
    (not_lt.mpr hle)

/-- Both-wing `m`-th power middle ABC cutoff in non-existence form: for `1 ≤ m`, if
`(z ^ (2 * m)) ^ (m + 1) ≤ 7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m)`, then `z ^ m` is not
the middle of a powerful triple. -/
theorem no_mth_power_powerfulTriple_violating_abc_cutoff {z m : ℕ} (hm1 : 1 ≤ m)
    (hle : (z ^ (2 * m)) ^ (m + 1) ≤ 7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m)) :
    ¬ IsPowerfulTriple (z ^ m) :=
  fun ht => absurd (abc_mth_power_middle_cutoff hm1 ht) (not_lt.mpr hle)

/-- Both-wing `m ≥ 5` middle ABC cutoff beating Reyssat's quality record in non-existence form:
for `5 ≤ m`, if `(z ^ (2 * m)) ^ 3 ≤ rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5`, then `z ^ m` is not
the middle of a powerful triple. -/
theorem no_fifth_power_powerfulTriple_violating_reyssat {z m : ℕ} (hm5 : 5 ≤ m)
    (hle : (z ^ (2 * m)) ^ 3 ≤ rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5) :
    ¬ IsPowerfulTriple (z ^ m) :=
  fun ht => absurd (abc_fifth_power_middle_beats_reyssat hm5 ht).1 (not_lt.mpr hle)

/-- Exact integer-power certification of Reyssat's ABC triple `(2, 3^10 * 109, 23^5)`
(`rad = 15042`): `2 + 3 ^ 10 * 109 = 23 ^ 5`, `(23 ^ 5) ^ 7 < 15042 ^ 12` (`q < 12 / 7`), and
`(23 ^ 5) ^ 3 < 15042 ^ 5` (`q < 5 / 3`). -/
theorem reyssat_abc_comparison :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
      (23 ^ 5) ^ 7 < 15042 ^ 12 ∧
      (23 ^ 5) ^ 3 < 15042 ^ 5 := by
  norm_num

/-- The `2 ^ d` consecutive odd-step integers `lo, lo + 2, ..., lo + 2 * (2 ^ d - 1)`. -/
def oddBlock (d lo : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ d)).image fun i => lo + 2 * i

/-- Base case `oddBlock 0 lo = {lo}`. -/
theorem oddBlock_zero (lo : ℕ) : oddBlock 0 lo = {lo} := by
  ext x
  simp only [oddBlock, pow_zero, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro rfl; exact ⟨0, by omega, by omega⟩

/-- Binary splitting of `oddBlock (d + 1) lo` into two disjoint halves of size `2 ^ d`. -/
theorem oddBlock_succ (d lo : ℕ) :
    oddBlock (d + 1) lo = oddBlock d lo ∪ oddBlock d (lo + 2 ^ (d + 1)) ∧
      Disjoint (oddBlock d lo) (oddBlock d (lo + 2 ^ (d + 1))) := by
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
  constructor
  · ext x
    simp only [oddBlock, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i < 2 ^ d
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr ⟨i - 2 ^ d, by omega, by omega⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨2 ^ d + j, by omega, by omega⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [oddBlock, Finset.mem_image, Finset.mem_range] at hx1 hx2
    rcases hx1 with ⟨i, hi, rfl⟩
    rcases hx2 with ⟨j, _, hj⟩
    omega

/-- Rational evaluation bridge equating `crtTree d lo` to the `Finset` product over `oddBlock d lo`. -/
theorem crtTree_rat_eq : ∀ (d lo : ℕ),
    0 < (crtTree d lo).2 ∧
      ((crtTree d lo).1 : ℚ) / ((crtTree d lo).2 : ℚ) =
        (oddBlock d lo).prod fun p => ((crtLeaf p).1 : ℚ) / ((crtLeaf p).2 : ℚ)
  | 0, lo => by
    rw [oddBlock_zero, Finset.prod_singleton]
    refine ⟨?_, rfl⟩
    change 0 < (crtLeaf lo).2
    unfold crtLeaf
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hp3⟩ := prime_of_checkOddPrime h.2
      dsimp only
      nlinarith
    · norm_num
  | d + 1, lo => by
    obtain ⟨hl_pos, hl_eq⟩ := crtTree_rat_eq d lo
    obtain ⟨hr_pos, hr_eq⟩ := crtTree_rat_eq d (lo + 2 ^ (d + 1))
    obtain ⟨hunion, hdisj⟩ := oddBlock_succ d lo
    refine ⟨Nat.mul_pos hl_pos hr_pos, ?_⟩
    rw [hunion, Finset.prod_union hdisj, ← hl_eq, ← hr_eq]
    change (((crtTree d lo).1 * (crtTree d (lo + 2 ^ (d + 1))).1 : ℕ) : ℚ) /
        (((crtTree d lo).2 * (crtTree d (lo + 2 ^ (d + 1))).2 : ℕ) : ℚ) = _
    push_cast
    set c : ℚ := ((crtTree d lo).2 : ℚ)
    set e : ℚ := ((crtTree d (lo + 2 ^ (d + 1))).2 : ℚ)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he : e ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hce : c * e ≠ 0 := mul_ne_zero hc he
    have hinv : (c * e)⁻¹ = c⁻¹ * e⁻¹ := by
      apply mul_left_cancel₀ hce
      calc
        (c * e) * (c * e)⁻¹ = 1 := mul_inv_cancel₀ hce
        _ = (c * c⁻¹) * (e * e⁻¹) := by rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ he, mul_one]
        _ = (c * e) * (c⁻¹ * e⁻¹) := by ring
    simp only [div_eq_mul_inv]
    rw [hinv]
    ring

/-- Soundness and completeness of `checkOddPrime p 1` on `p ≤ 997` (`997 < 67 ^ 2`). -/
theorem checkOddPrime_one_iff_prime_le_997 {p : ℕ} (hp997 : p ≤ 997) :
    checkOddPrime p 1 = true ↔ 3 ≤ p ∧ Nat.Prime p := by
  constructor
  · intro hok
    obtain ⟨hp, hp3⟩ := prime_of_checkOddPrime hok
    exact ⟨hp3, hp⟩
  · rintro ⟨hp3, hp⟩
    by_cases h3 : p = 3
    · subst h3; decide
    · have hp_ne2 : p ≠ 2 := by omega
      have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
      have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have hp5 : 5 ≤ p := by omega
      have hp_lt_sq : p < (3 + 64 * 1) ^ 2 := by omega
      have hall2 : ∀ (k cur : ℕ), 2 ≤ cur → oddNoDivAux k cur p = true := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k' ih =>
          intro cur hcur2
          simp only [oddNoDivAux, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            bne_iff_ne, ne_eq]
          refine ⟨?_, ih (cur + 2) (by omega)⟩
          by_cases hle : p ≤ cur
          · exact Or.inl hle
          · right
            intro hmod
            rcases hp.eq_one_or_self_of_dvd cur (Nat.dvd_of_mod_eq_zero hmod) with
              heq1 | heqp <;> omega
      have hnodiv : oddNoDiv2D 1 3 p = true := by
        simp [oddNoDiv2D, hall2 32 3 (by omega)]
      have hbeq : (p == 3) = false := beq_false_of_ne h3
      unfold checkOddPrime
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      exact ⟨⟨⟨hp5, hp_mod2⟩, hp_lt_sq⟩, hnodiv⟩

/-- Pure-`Finset` CRT sieve density theorem at `P = 997`:
`δ(997) = (1 / 4) * ∏_{3 ≤ p ≤ 997, p prime} oddLocalDensity p` satisfies
`0 < δ(997)`, `818 * δ(997) ≤ 1`, `1 < 819 * δ(997)` (so `⌊1 / δ(997)⌋ = 818`), and
`800 * δ(997) < 1` (so `δ(997) < 1 / 800`). -/
theorem sieve_density_997_finset :
    let δ : ℚ := (1 / 4 : ℚ) *
      ((Finset.range 998).filter fun p => 3 ≤ p ∧ Nat.Prime p).prod oddLocalDensity
    0 < δ ∧ 818 * δ ≤ 1 ∧ 1 < 819 * δ ∧ 800 * δ < 1 := by
  set P997 : Finset ℕ := (Finset.range 998).filter fun p => 3 ≤ p ∧ Nat.Prime p
  have hsub : P997 ⊆ oddBlock 9 3 := by
    intro p hp
    simp only [P997, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hp998, hp3, hp_prime⟩
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨k, hk⟩
    simp only [oddBlock, Finset.mem_image, Finset.mem_range]
    exact ⟨k - 1, by omega, by omega⟩
  have hunion : oddBlock 9 3 = P997 ∪ (oddBlock 9 3 \ P997) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ P997
    · exact ⟨fun _ => Or.inl hx, fun _ => hsub hx⟩
    · simp [hx]
  have hprod_P997 :
      P997.prod (fun p => ((crtLeaf p).1 : ℚ) / ((crtLeaf p).2 : ℚ)) =
        P997.prod oddLocalDensity := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [P997, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hp998, hp3, hp_prime⟩
    have hp997 : p ≤ 997 := by omega
    have hchk : checkOddPrime p 1 = true :=
      (checkOddPrime_one_iff_prime_le_997 hp997).mpr ⟨hp3, hp_prime⟩
    have hcond : ((p ≤ 997) && checkOddPrime p 1) = true := by simp [hp997, hchk]
    unfold crtLeaf oddLocalDensity
    simp only [hcond, ↓reduceIte]
    have hsq : p * p = p ^ 2 := (sq p).symm
    rw [hsq, Nat.cast_pow]
  have hprod_rest :
      (oddBlock 9 3 \ P997).prod (fun p => ((crtLeaf p).1 : ℚ) / ((crtLeaf p).2 : ℚ)) = 1 := by
    have h1 : (oddBlock 9 3 \ P997).prod (fun p => ((crtLeaf p).1 : ℚ) / ((crtLeaf p).2 : ℚ)) =
        (oddBlock 9 3 \ P997).prod (fun _ => (1 : ℚ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnot : p ∉ P997 := (Finset.mem_sdiff.mp hp).2
      have hcond : ((p ≤ 997) && checkOddPrime p 1) = false := by
        by_cases hp997 : p ≤ 997
        · have hchk_false : checkOddPrime p 1 = false := by
            cases h : checkOddPrime p 1
            · rfl
            · obtain ⟨hp3, hp_prime⟩ := (checkOddPrime_one_iff_prime_le_997 hp997).mp h
              exact False.elim
                (hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp3, hp_prime⟩))
          simp only [hchk_false, Bool.and_false]
        · simp [hp997]
      unfold crtLeaf
      simp [hcond]
    rw [h1]
    simp
  obtain ⟨htree_pos, htree_eq⟩ := crtTree_rat_eq 9 3
  have hdisj_P : Disjoint P997 (oddBlock 9 3 \ P997) := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    exact (Finset.mem_sdiff.mp hxs).2 hx
  have hprod_eq : P997.prod oddLocalDensity =
      ((crtTree 9 3).1 : ℚ) / ((crtTree 9 3).2 : ℚ) := by
    rw [htree_eq, hunion, Finset.prod_union hdisj_P, hprod_P997, hprod_rest,
      mul_one]
  set num := crtDensity997NumDen.1
  set den := crtDensity997NumDen.2
  have hnum_eq : num = (crtTree 9 3).1 := rfl
  have hden_eq : den = 4 * (crtTree 9 3).2 := rfl
  have h997 : 0 < num ∧ den / num = 818 ∧ 800 * num < den := sieve_density_997
  rcases h997 with ⟨hnum_pos, hdiv818, h800⟩
  have hden_pos_nat : 0 < den := by omega
  have h818_le_nat : 818 * num ≤ den := by
    have hdm := Nat.div_add_mod den num
    rw [hdiv818] at hdm
    omega
  have hlt_819_nat : den < 819 * num := by
    have hdm := Nat.div_add_mod den num
    have hmod_lt : den % num < num := Nat.mod_lt den hnum_pos
    rw [hdiv818] at hdm
    omega
  set δ : ℚ := (1 / 4 : ℚ) * P997.prod oddLocalDensity
  have hδ_eq : δ = (num : ℚ) / (den : ℚ) := by
    dsimp only [δ]
    rw [hprod_eq, hnum_eq, hden_eq]
    push_cast
    set tden : ℚ := ((crtTree 9 3).2 : ℚ)
    have h4 : (4 : ℚ) ≠ 0 := by norm_num
    have htden : tden ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4t : (4 : ℚ) * tden ≠ 0 := mul_ne_zero h4 htden
    have hinv : ((4 : ℚ) * tden)⁻¹ = (4 : ℚ)⁻¹ * tden⁻¹ := by
      apply mul_left_cancel₀ h4t
      calc
        ((4 : ℚ) * tden) * ((4 : ℚ) * tden)⁻¹ = 1 := mul_inv_cancel₀ h4t
        _ = ((4 : ℚ) * (4 : ℚ)⁻¹) * (tden * tden⁻¹) := by
          rw [mul_inv_cancel₀ h4, mul_inv_cancel₀ htden, mul_one]
        _ = ((4 : ℚ) * tden) * ((4 : ℚ)⁻¹ * tden⁻¹) := by ring
    simp only [div_eq_mul_inv]
    rw [hinv]
    ring
  have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos_nat
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h818_q : (818 : ℚ) * (num : ℚ) ≤ (den : ℚ) := by exact_mod_cast h818_le_nat
  have h819_q : (den : ℚ) < (819 : ℚ) * (num : ℚ) := by exact_mod_cast hlt_819_nat
  have h800_q : (800 : ℚ) * (num : ℚ) < (den : ℚ) := by exact_mod_cast h800
  have hmul_den : δ * (den : ℚ) = (num : ℚ) := by
    calc
      δ * (den : ℚ) = (num : ℚ) * ((den : ℚ) * (den : ℚ)⁻¹) := by
        rw [hδ_eq, div_eq_mul_inv]; ring
      _ = (num : ℚ) := by rw [mul_inv_cancel₀ hden_ne, mul_one]
  show 0 < δ ∧ 818 * δ ≤ 1 ∧ 1 < 819 * δ ∧ 800 * δ < 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge 0 δ with h | h
    · exact h
    · nlinarith
  · rcases le_or_gt (818 * δ) 1 with h | h
    · exact h
    · nlinarith
  · rcases lt_or_ge 1 (819 * δ) with h | h
    · exact h
    · nlinarith
  · rcases lt_or_ge (800 * δ) 1 with h | h
    · exact h
    · nlinarith

end ErdosMollinWalsh

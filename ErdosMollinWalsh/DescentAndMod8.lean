/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith

/-!
# 2-Adic / Mod-8 Split & Squared-Powerful Iterated Fermat Descent

Formalizes the arithmetic core for consecutive powerful triples (Erdős Problem #364).
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

1. **Arithmetic Predicates & Canonical `a^2 * b^3` Representation**:
   - `IsPowerful m := 1 ≤ m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m`.
   - `IsPowerfulTriple n := 2 ≤ n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)`.
   - `isPowerful_iff_exists_sq_mul_cube_squarefree`: exact equivalence with `m = a ^ 2 * b ^ 3`
     (`1 ≤ a`, `1 ≤ b`, `Squarefree b`), uniqueness `sq_mul_cube_squarefree_unique`, and odd
     mod-8 reduction `odd_sq_mul_cube_mod_eight` (`Odd a ∧ Odd b ∧ m % 8 = b % 8`).
2. **2-Adic / Mod-8 Split (`outer_powerful_mod8_split`, `powerfulTriple_mod8_split`,
   `not_even_power_pred`)**:
   - Every `IsPowerfulTriple n` satisfies `4 ∣ n`, `4 ≤ n`, pairwise coprimality of
     `(n - 1, n, n + 1)`, and `(b_- * b_+) % 8 = 7`.
   - Globally across both 2-adic branches, `n - 1 ≠ y ^ (2 * r)` for all `r ≥ 1`.
   - **Case A (`8 ∣ n`)**: `b_- % 8 = 7 ∧ b_+ % 8 = 1` (`7 ≤ b_-`).
   - **Case B (`n % 8 = 4`)**: `b_- % 8 = 3 ∧ b_+ % 8 = 5`, neither `n - 1` nor `n + 1` is an
     even power `y ^ (2 * r)`, `15 ≤ b_- * b_+`, and `¬ Nat.Prime (b_- * b_+)`.
   - Adjacent squares (`no_adjacent_squares_in_powerfulTriple`, unconditional) and adjacent pure
     powers under explicit `CatalanHypothesis` (`no_adjacent_pure_powers_of_catalan`).
3. **Squared-Powerful Descent (`squared_powerful_descent`, `minimal_powerfulTriple_ne_even_power`,
   `four_pow_mul_sq_descent`, `r1_odd_w_counterexample`)**:
   - Squared-powerful descent from `m ^ 2` to strictly smaller `m < m ^ 2` with `m ^ 2 + 1`
     simultaneously powerful.
   - Unconditional exclusion `n ≠ z ^ (2 * k)` (`2 ≤ k`) for any minimal powerful triple `n`.
   - Exact iff characterization `(IsPowerful (2 ^ r * w) ∧ 4 ∣ 2 ^ r * w) ↔ 2 ≤ r ∨ 2 ∣ w` for
     powerful `w`, yielding `four_pow_mul_sq_descent` and sharp boundary witness
     `r1_odd_w_counterexample` (`r = 1, w ∈ {9, 49}`).
-/

@[expose] public section

namespace ErdosMollinWalsh

/-! ## 1. `IsPowerful`, `IsPowerfulTriple`, and Canonical `a^2 * b^3` Decomposition -/

/-- A positive integer `m ≥ 1` is powerful (2-full / squarefull) if `p ^ 2 ∣ m` for every prime
`p ∣ m`. -/
def IsPowerful (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

/-- `n` is the middle of a consecutive powerful triple `(n - 1, n, n + 1)` (`n ≥ 2`). -/
def IsPowerfulTriple (n : ℕ) : Prop :=
  2 ≤ n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)

/-- `m` is a pure power `x ^ p` with `x ≥ 2` and `p ≥ 2` (for Proposition 25). -/
def IsPurePower (m : ℕ) : Prop :=
  ∃ x p : ℕ, 2 ≤ x ∧ 2 ≤ p ∧ m = x ^ p

/-- Catalan–Mihăilescu. For `x, y, p, q ≥ 2`, `x ^ p + 1 = y ^ q` has only `2 ^ 3 + 1 = 3 ^ 2`. -/
def CatalanHypothesis : Prop :=
  ∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ p → 2 ≤ q → x ^ p + 1 = y ^ q →
    x = 2 ∧ p = 3 ∧ y = 3 ∧ q = 2

/-- `1` is powerful. -/
theorem isPowerful_one : IsPowerful 1 := by
  refine ⟨le_refl 1, fun p hp hdvd => ?_⟩
  exfalso
  exact hp.not_dvd_one hdvd

/-- `IsPowerful` is closed under multiplication. -/
theorem isPowerful_mul {m n : ℕ} (hm : IsPowerful m) (hn : IsPowerful n) :
    IsPowerful (m * n) := by
  refine ⟨Nat.mul_pos hm.1 hn.1, fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.mp hdvd with hpm | hpn
  · exact (hm.2 p hp hpm).trans (dvd_mul_right m n)
  · exact (hn.2 p hp hpn).trans (dvd_mul_left n m)

/-- Every power `m ^ k` (`1 ≤ m`, `2 ≤ k`) is powerful. -/
theorem isPowerful_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    IsPowerful (m ^ k) := by
  refine ⟨Nat.one_le_pow k m hm, fun p hp hdvd => ?_⟩
  have hpm : p ∣ m := hp.dvd_of_dvd_pow hdvd
  exact (Nat.pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd hpm k)

/-- Every `a ^ 2 * b ^ 3` (`1 ≤ a`, `1 ≤ b`) is powerful. -/
theorem isPowerful_sq_mul_cube {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsPowerful (a ^ 2 * b ^ 3) :=
  isPowerful_mul (isPowerful_pow ha (by norm_num)) (isPowerful_pow hb (by norm_num))

/-- For coprime `m` and `n`, `m * n` is powerful iff both `m` and `n` are powerful. -/
theorem isPowerful_coprime_mul_iff {m n : ℕ} (hcop : Nat.Coprime m n) :
    IsPowerful (m * n) ↔ IsPowerful m ∧ IsPowerful n := by
  constructor
  · rintro ⟨hpos, hpow⟩
    have hm1 : 1 ≤ m := Nat.pos_of_mul_pos_right hpos
    have hn1 : 1 ≤ n := Nat.pos_of_mul_pos_left hpos
    refine ⟨⟨hm1, fun p hp hpm => ?_⟩, ⟨hn1, fun p hp hpn => ?_⟩⟩
    · have hp2_mn : p ^ 2 ∣ m * n := hpow p hp (hpm.trans (dvd_mul_right m n))
      have hcop_pn : Nat.Coprime (p ^ 2) n :=
        ((hp.coprime_iff_not_dvd.mpr fun hpn =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn))).pow_left 2
      exact hcop_pn.dvd_of_dvd_mul_right hp2_mn
    · have hp2_mn : p ^ 2 ∣ m * n := hpow p hp (hpn.trans (dvd_mul_left n m))
      have hcop_pm : Nat.Coprime (p ^ 2) m :=
        ((hp.coprime_iff_not_dvd.mpr fun hpm =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn))).pow_left 2
      exact hcop_pm.dvd_of_dvd_mul_left hp2_mn
  · rintro ⟨hm, hn⟩
    exact isPowerful_mul hm hn

/-- Any even powerful integer is divisible by `4`. -/
theorem four_dvd_of_isPowerful_even {m : ℕ} (hm : IsPowerful m) (heven : 2 ∣ m) :
    4 ∣ m := by
  simpa using hm.2 2 Nat.prime_two heven

/-- Canonical representation: `IsPowerful m` iff `m = a ^ 2 * b ^ 3` for some `a, b ≥ 1` with
`Squarefree b`. -/
theorem isPowerful_iff_exists_sq_mul_cube_squarefree (m : ℕ) :
    IsPowerful m ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  constructor
  · revert m
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm1 : m = 1
      · exact ⟨1, 1, le_refl 1, le_refl 1, squarefree_one, by omega⟩
      · have hm2 : 2 ≤ m := by have := hm.1; omega
        set p := m.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        have : Fact p.Prime := ⟨hp⟩
        set e := padicValNat p m
        have hm_ne0 : m ≠ 0 := by omega
        have hp2_dvd : p ^ 2 ∣ m := hm.2 p hp hp_dvd
        have he_ge2 : 2 ≤ e := (padicValNat_dvd_iff_le hm_ne0).mp hp2_dvd
        have hpe_dvd : p ^ e ∣ m := pow_padicValNat_dvd
        set m' := m / p ^ e
        have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
        have hpe_gt1 : 1 < p ^ e := by
          calc
            1 < 2 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_ge2
        have hm'_pos : 1 ≤ m' := by
          by_contra h0
          have hm'0 : m' = 0 := Nat.eq_zero_of_not_pos h0
          rw [hm'0, mul_zero] at hm_eq
          omega
        have hm'_lt : m' < m := by
          rw [hm_eq]
          exact lt_mul_of_one_lt_left hm'_pos hpe_gt1
        have hp_not_dvd_m' : ¬ p ∣ m' := by
          rintro ⟨k, hk⟩
          have hdvd_succ : p ^ (e + 1) ∣ m := by
            refine ⟨k, ?_⟩
            rw [hm_eq, hk, pow_succ]
            ring
          have hle : e + 1 ≤ e := (padicValNat_dvd_iff_le hm_ne0).mp hdvd_succ
          omega
        have hcop_pm' : Nat.Coprime (p ^ e) m' :=
          (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m').pow_left e
        have hm'_pow : IsPowerful m' := by
          have hmul_pow : IsPowerful (p ^ e * m') := hm_eq ▸ hm
          exact ((isPowerful_coprime_mul_iff hcop_pm').mp hmul_pow).2
        obtain ⟨a', b', ha'1, hb'1, hb'_sqf, hm'_eq⟩ := ih m' hm'_lt hm'_pow
        have hp_not_dvd_b' : ¬ p ∣ b' := by
          intro hpb'
          apply hp_not_dvd_m'
          rw [hm'_eq]
          exact (hpb'.trans (dvd_pow_self b' (by norm_num))).trans (dvd_mul_left _ _)
        have hcop_pb' : Nat.Coprime p b' := hp.coprime_iff_not_dvd.mpr hp_not_dvd_b'
        rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
        · have he_eq : e = 2 * k := by omega
          refine ⟨p ^ k * a', b', Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero k hp.ne_zero)) ha'1,
            hb'1, hb'_sqf, ?_⟩
          rw [hm_eq, hm'_eq, he_eq]
          ring
        · set j := k - 1
          have he_eq : e = 2 * j + 3 := by omega
          refine ⟨p ^ j * a', p * b',
            Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero j hp.ne_zero)) ha'1,
            Nat.mul_pos hp.pos hb'1,
            (Nat.squarefree_mul hcop_pb').mpr ⟨hp.squarefree, hb'_sqf⟩, ?_⟩
          rw [hm_eq, hm'_eq, he_eq]
          ring
  · rintro ⟨a, b, ha, hb, _, rfl⟩
    exact isPowerful_sq_mul_cube ha hb

/-- A squarefree positive integer `y₁` divides `y₂` whenever every prime dividing `y₁` divides `y₂`. -/
theorem dvd_of_squarefree_of_forall_prime_dvd {y₁ y₂ : ℕ}
    (hy₁ : 1 ≤ y₁) (hsq : Squarefree y₁)
    (hp_imp : ∀ p : ℕ, Nat.Prime p → p ∣ y₁ → p ∣ y₂) :
    y₁ ∣ y₂ := by
  revert y₁
  intro y₁
  induction y₁ using Nat.strong_induction_on with
  | h y₁ ih =>
    intro hy₁ hsq hp_imp
    by_cases h1 : y₁ = 1
    · rw [h1]; exact one_dvd y₂
    · set p := y₁.minFac
      have hp : Nat.Prime p := Nat.minFac_prime h1
      have hp_dvd_y1 : p ∣ y₁ := Nat.minFac_dvd y₁
      rcases hp_dvd_y1 with ⟨q, hq_eq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq_eq
        omega
      have hq_lt : q < y₁ := by
        rw [hq_eq]
        exact lt_mul_of_one_lt_left hq_pos hp.one_lt
      have hq_sqf : Squarefree q :=
        hsq.squarefree_of_dvd (hq_eq ▸ dvd_mul_left q p)
      have hp_not_dvd_q : ¬ p ∣ q := by
        rintro ⟨t, rfl⟩
        have hpp : p * p ∣ y₁ := ⟨t, by rw [hq_eq]; ring⟩
        exact hp.not_isUnit (hsq p hpp)
      have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hp_not_dvd_q
      have hq_dvd : q ∣ y₂ := ih q hq_lt hq_pos hq_sqf fun r hr hrq =>
        hp_imp r hr (hq_eq ▸ hrq.trans (dvd_mul_left q p))
      have hp_dvd : p ∣ y₂ := hp_imp p hp (hq_eq ▸ dvd_mul_right p q)
      rw [hq_eq]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd

/-- Uniqueness of the canonical `(a, b)` decomposition `m = a ^ 2 * b ^ 3` with `Squarefree b`. -/
theorem sq_mul_cube_squarefree_unique {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hsq₁ : Squarefree b₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂) (hsq₂ : Squarefree b₂)
    (heq : a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hdvd_symm : ∀ {x₁ y₁ x₂ y₂ : ℕ}, 1 ≤ x₁ → 1 ≤ y₁ → Squarefree y₁ →
      1 ≤ x₂ → 1 ≤ y₂ → x₁ ^ 2 * y₁ ^ 3 = x₂ ^ 2 * y₂ ^ 3 → y₁ ∣ y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hsy₁ hx₂ hy₂ hxy
    refine dvd_of_squarefree_of_forall_prime_dvd hy₁ hsy₁ fun p hp hpy₁ => ?_
    have : Fact p.Prime := ⟨hp⟩
    have hy₁0 : y₁ ≠ 0 := by omega
    have hx₁0 : x₁ ≠ 0 := by omega
    have hx₂0 : x₂ ≠ 0 := by omega
    have hy₂0 : y₂ ≠ 0 := by omega
    have hp2_not_y₁ : ¬ p ^ 2 ∣ y₁ := by
      intro hp2
      exact hp.not_isUnit (hsy₁ p (by simpa [sq] using hp2))
    have hval_y₁_ge1 : 1 ≤ padicValNat p y₁ :=
      one_le_padicValNat_of_dvd hy₁0 hpy₁
    have hval_y₁_lt2 : ¬ 2 ≤ padicValNat p y₁ :=
      fun hle => hp2_not_y₁ ((padicValNat_dvd_iff_le hy₁0).mpr hle)
    have hval_y₁ : padicValNat p y₁ = 1 := by omega
    have hval_lhs : padicValNat p (x₁ ^ 2 * y₁ ^ 3) = 2 * padicValNat p x₁ + 3 := by
      simp [padicValNat.mul (pow_ne_zero 2 hx₁0) (pow_ne_zero 3 hy₁0), hval_y₁]
    have hval_rhs : padicValNat p (x₂ ^ 2 * y₂ ^ 3) =
        2 * padicValNat p x₂ + 3 * padicValNat p y₂ := by
      simp [padicValNat.mul (pow_ne_zero 2 hx₂0) (pow_ne_zero 3 hy₂0)]
    have hval_eq : 2 * padicValNat p x₁ + 3 = 2 * padicValNat p x₂ + 3 * padicValNat p y₂ := by
      rw [← hval_lhs, hxy, hval_rhs]
    by_contra hp_not_y₂
    have hval_y₂0 : padicValNat p y₂ = 0 := padicValNat.eq_zero_of_not_dvd hp_not_y₂
    rw [hval_y₂0] at hval_eq
    omega
  have hb12 : b₁ ∣ b₂ := hdvd_symm ha₁ hb₁ hsq₁ ha₂ hb₂ heq
  have hb21 : b₂ ∣ b₁ := hdvd_symm ha₂ hb₂ hsq₂ ha₁ hb₁ heq.symm
  have hb_eq : b₁ = b₂ := Nat.dvd_antisymm hb12 hb21
  subst hb_eq
  have hb3_pos : 0 < b₁ ^ 3 := Nat.pow_pos hb₁
  have ha_sq_eq : a₁ ^ 2 = a₂ ^ 2 := Nat.eq_of_mul_eq_mul_right hb3_pos heq
  have ha_eq : a₁ = a₂ := by nlinarith
  exact ⟨ha_eq, rfl⟩

/-- The square of every odd natural number is congruent to `1` modulo `8`. -/
theorem odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  rcases hx with ⟨k, rfl⟩
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have hev : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  rcases hev with ⟨t, ht⟩
  rw [h, ht]
  omega

/-- For natural numbers `a, b` with `m = a ^ 2 * b ^ 3` odd, `a` and `b` are odd and `m % 8 = b % 8`. -/
theorem odd_sq_mul_cube_mod_eight {m a b : ℕ} (hm_odd : Odd m) (hm_eq : m = a ^ 2 * b ^ 3) :
    Odd a ∧ Odd b ∧ m % 8 = b % 8 := by
  rw [hm_eq] at hm_odd
  obtain ⟨ha2_odd, hb3_odd⟩ := Nat.odd_mul.mp hm_odd
  have ha_odd : Odd a := ha2_odd.of_dvd_nat (dvd_pow_self a (by norm_num))
  have hb_odd : Odd b := hb3_odd.of_dvd_nat (dvd_pow_self b (by norm_num))
  have hab_odd : Odd (a * b) := ha_odd.mul hb_odd
  have hrew : a ^ 2 * b ^ 3 = (a * b) ^ 2 * b := by ring
  have hmod : m % 8 = b % 8 := by
    rw [hm_eq, hrew, Nat.mul_mod, odd_sq_mod_eight hab_odd, one_mul, Nat.mod_mod]
  exact ⟨ha_odd, hb_odd, hmod⟩

/-! ## 2. Theorem 22 & Propositions 24 and 25: 2-Adic / Mod-8 Split & Pure-Power Exclusions -/

/-- Fundamental divisibility and pairwise coprimality of every `IsPowerfulTriple n`:
`4 ∣ n`, `4 ≤ n`, and `n - 1, n, n + 1` are pairwise coprime. -/
theorem powerfulTriple_basic {n : ℕ} (ht : IsPowerfulTriple n) :
    4 ∣ n ∧ 4 ≤ n ∧
      Nat.Coprime (n - 1) (n + 1) ∧ Nat.Coprime (n - 1) n ∧ Nat.Coprime n (n + 1) := by
  rcases ht with ⟨hn2, hm1, hn, hp1⟩
  have hn_even : 2 ∣ n := by
    by_contra hnot_even
    have hm1_even : 2 ∣ n - 1 := by omega
    have hp1_even : 2 ∣ n + 1 := by omega
    have h4m1 : 4 ∣ n - 1 := four_dvd_of_isPowerful_even hm1 hm1_even
    have h4p1 : 4 ∣ n + 1 := four_dvd_of_isPowerful_even hp1 hp1_even
    omega
  have h4n : 4 ∣ n := four_dvd_of_isPowerful_even hn hn_even
  have hn4 : 4 ≤ n := by omega
  have hcop_m1_n : Nat.Coprime (n - 1) n := by
    have : n = (n - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_n_p1 : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_m1_p1 : Nat.Coprime (n - 1) (n + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (n - 1) (n + 1)
    have hg_m1 : g ∣ n - 1 := Nat.gcd_dvd_left (n - 1) (n + 1)
    have hg_p1 : g ∣ n + 1 := Nat.gcd_dvd_right (n - 1) (n + 1)
    have hg_2 : g ∣ 2 := by
      have hdiff : n + 1 - (n - 1) = 2 := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hg_p1 hg_m1
    have hg_odd : ¬ 2 ∣ g := by
      intro h2g
      have : 2 ∣ n - 1 := h2g.trans hg_m1
      omega
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left (n + 1) (by omega)
    omega
  exact ⟨h4n, hn4, hcop_m1_p1, hcop_m1_n, hcop_n_p1⟩

/-- **Global Lower-Neighbor Even-Power Exclusion (`Corollary 23`)**:
For every `IsPowerfulTriple n`, `n - 1` is NEVER an even power `y ^ (2 * r)` (`1 ≤ r`), in
particular never a square. -/
theorem not_even_power_pred {n : ℕ} (ht : IsPowerfulTriple n) :
    ∀ y r : ℕ, 1 ≤ r → n - 1 ≠ y ^ (2 * r) := by
  obtain ⟨h4n, hn4, _, _, _⟩ := powerfulTriple_basic ht
  intro y r _ heq
  have hmod4 : (n - 1) % 4 = 3 := by omega
  have hsq : y ^ (2 * r) = (y ^ r) ^ 2 := by rw [pow_mul']
  rw [heq, hsq] at hmod4
  set x := y ^ r
  have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hsq_mod : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [sq, Nat.mul_mod]
  rcases hx4 with h | h | h | h <;> rw [hsq_mod, h] at hmod4 <;> omega

/-- **Theorem 22 — Case A (`8 ∣ n`)**:
Writing `n - 1 = a_m ^ 2 * b_m ^ 3` and `n + 1 = a_p ^ 2 * b_p ^ 3` with `Squarefree b_m, b_p`,
if `8 ∣ n`, then `b_m % 8 = 7`, `b_p % 8 = 1`, `7 ≤ b_m`, `(b_m * b_p) % 8 = 7`, and
`∀ y r, 1 ≤ r → n - 1 ≠ y ^ (2 * r)`. -/
theorem powerfulTriple_caseA_eight_dvd {n a_m b_m a_p b_p : ℕ}
    (ht : IsPowerfulTriple n) (h8 : 8 ∣ n)
    (hm_eq : n - 1 = a_m ^ 2 * b_m ^ 3) (hp_eq : n + 1 = a_p ^ 2 * b_p ^ 3) :
    b_m % 8 = 7 ∧ b_p % 8 = 1 ∧ 7 ≤ b_m ∧ (b_m * b_p) % 8 = 7 ∧
      (∀ y r : ℕ, 1 ≤ r → n - 1 ≠ y ^ (2 * r)) := by
  obtain ⟨_, hn4, _, _, _⟩ := powerfulTriple_basic ht
  have hm_odd : Odd (n - 1) := by
    rw [Nat.odd_iff]; omega
  have hp_odd : Odd (n + 1) := by
    rw [Nat.odd_iff]; omega
  obtain ⟨_, _, hbm_mod⟩ := odd_sq_mul_cube_mod_eight hm_odd hm_eq
  obtain ⟨_, _, hbp_mod⟩ := odd_sq_mul_cube_mod_eight hp_odd hp_eq
  have hm8 : (n - 1) % 8 = 7 := by omega
  have hp8 : (n + 1) % 8 = 1 := by omega
  have hbm8 : b_m % 8 = 7 := by omega
  have hbp8 : b_p % 8 = 1 := by omega
  have hprod8 : (b_m * b_p) % 8 = 7 := by
    rw [Nat.mul_mod, hbm8, hbp8]
  exact ⟨hbm8, hbp8, by omega, hprod8, not_even_power_pred ht⟩

/-- **Theorem 22 — Case B (`n % 8 = 4`, i.e., `v_2(n) = 2`)**:
Writing `n - 1 = a_m ^ 2 * b_m ^ 3` and `n + 1 = a_p ^ 2 * b_p ^ 3` with `Squarefree b_m, b_p`,
if `n % 8 = 4`, then `b_m % 8 = 3`, `b_p % 8 = 5`, `3 ≤ b_m`, `5 ≤ b_p`, `(b_m * b_p) % 8 = 7`,
`15 ≤ b_m * b_p`, `¬ Nat.Prime (b_m * b_p)`, and neither `n - 1` nor `n + 1` equals `y ^ (2 * r)`
(`1 ≤ r`). -/
theorem powerfulTriple_caseB_mod8_eq_4 {n a_m b_m a_p b_p : ℕ}
    (ht : IsPowerfulTriple n) (h4mod8 : n % 8 = 4)
    (hm_eq : n - 1 = a_m ^ 2 * b_m ^ 3) (hp_eq : n + 1 = a_p ^ 2 * b_p ^ 3) :
    b_m % 8 = 3 ∧ b_p % 8 = 5 ∧ 3 ≤ b_m ∧ 5 ≤ b_p ∧
      (b_m * b_p) % 8 = 7 ∧ 15 ≤ b_m * b_p ∧ ¬ Nat.Prime (b_m * b_p) ∧
      (∀ y r : ℕ, 1 ≤ r → n - 1 ≠ y ^ (2 * r)) ∧
      (∀ y r : ℕ, 1 ≤ r → n + 1 ≠ y ^ (2 * r)) := by
  have hm_odd : Odd (n - 1) := by rw [Nat.odd_iff]; omega
  have hp_odd : Odd (n + 1) := by rw [Nat.odd_iff]; omega
  obtain ⟨_, _, hbm_mod⟩ := odd_sq_mul_cube_mod_eight hm_odd hm_eq
  obtain ⟨_, _, hbp_mod⟩ := odd_sq_mul_cube_mod_eight hp_odd hp_eq
  have hm8 : (n - 1) % 8 = 3 := by omega
  have hp8 : (n + 1) % 8 = 5 := by omega
  have hbm8 : b_m % 8 = 3 := by omega
  have hbp8 : b_p % 8 = 5 := by omega
  have hbm3 : 3 ≤ b_m := by omega
  have hbp5 : 5 ≤ b_p := by omega
  have hprod8 : (b_m * b_p) % 8 = 7 := by
    rw [Nat.mul_mod, hbm8, hbp8]
  have hprod15 : 15 ≤ b_m * b_p := Nat.mul_le_mul hbm3 hbp5
  have hnot_prime : ¬ Nat.Prime (b_m * b_p) := by
    intro hpr
    rcases (Nat.prime_mul_iff.mp hpr) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hnot_even_p1 : ∀ y r : ℕ, 1 ≤ r → n + 1 ≠ y ^ (2 * r) := by
    intro y r _ heq
    have hsq : y ^ (2 * r) = (y ^ r) ^ 2 := by rw [pow_mul']
    rw [heq, hsq] at hp8
    set x := y ^ r
    have hx8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    have hsq_mod : x ^ 2 % 8 = (x % 8) * (x % 8) % 8 := by rw [sq, Nat.mul_mod]
    rcases hx8 with h | h | h | h | h | h | h | h <;> rw [hsq_mod, h] at hp8 <;> omega
  exact ⟨hbm8, hbp8, hbm3, hbp5, hprod8, hprod15, hnot_prime,
    not_even_power_pred ht, hnot_even_p1⟩

/-- **Complete Theorem 22 (`powerfulTriple_mod8_split`)**:
Unified 2-adic / mod-8 split for any `IsPowerfulTriple n` and its canonical outer decompositions
`n - 1 = a_m ^ 2 * b_m ^ 3`, `n + 1 = a_p ^ 2 * b_p ^ 3` (`Squarefree b_m`, `Squarefree b_p`):
`b_m, b_p` are coprime odd squarefree integers with `Squarefree (b_m * b_p)`,
`(b_m * b_p) % 8 = 7` (`7 ≤ b_m * b_p`), and either `8 ∣ n` (Case A: `(b_m, b_p) ≡ (7, 1)`) or
`n % 8 = 4` (Case B: `(b_m, b_p) ≡ (3, 5)`, `15 ≤ b_m * b_p`, composite). -/
theorem powerfulTriple_mod8_split {n a_m b_m a_p b_p : ℕ}
    (ht : IsPowerfulTriple n)
    (hsq_m : Squarefree b_m) (hsq_p : Squarefree b_p)
    (hm_eq : n - 1 = a_m ^ 2 * b_m ^ 3) (hp_eq : n + 1 = a_p ^ 2 * b_p ^ 3) :
    4 ∣ n ∧ 4 ≤ n ∧
      Nat.Coprime b_m b_p ∧ Squarefree (b_m * b_p) ∧
      (b_m * b_p) % 8 = 7 ∧ 7 ≤ b_m * b_p ∧
      ((8 ∣ n ∧ b_m % 8 = 7 ∧ b_p % 8 = 1) ∨
       (n % 8 = 4 ∧ b_m % 8 = 3 ∧ b_p % 8 = 5 ∧ 15 ≤ b_m * b_p ∧ ¬ Nat.Prime (b_m * b_p))) := by
  obtain ⟨h4n, hn4, hcop_mp, _, _⟩ := powerfulTriple_basic ht
  have hcop_b : Nat.Coprime b_m b_p := by
    have hdvd_m : b_m ∣ n - 1 := by
      rw [hm_eq]; exact (dvd_pow_self b_m (by norm_num)).trans (dvd_mul_left _ _)
    have hdvd_p : b_p ∣ n + 1 := by
      rw [hp_eq]; exact (dvd_pow_self b_p (by norm_num)).trans (dvd_mul_left _ _)
    exact hcop_mp.coprime_dvd_left hdvd_m |>.coprime_dvd_right hdvd_p
  have hsq_prod : Squarefree (b_m * b_p) := (Nat.squarefree_mul hcop_b).mpr ⟨hsq_m, hsq_p⟩
  have hsplit8 : 8 ∣ n ∨ n % 8 = 4 := by omega
  rcases hsplit8 with h8 | h4m8
  · obtain ⟨hbm8, hbp8, _, hprod8, _⟩ :=
      powerfulTriple_caseA_eight_dvd ht h8 hm_eq hp_eq
    exact ⟨h4n, hn4, hcop_b, hsq_prod, hprod8, by omega, Or.inl ⟨h8, hbm8, hbp8⟩⟩
  · obtain ⟨hbm8, hbp8, _, _, hprod8, hprod15, hnpr, _, _⟩ :=
      powerfulTriple_caseB_mod8_eq_4 ht h4m8 hm_eq hp_eq
    exact ⟨h4n, hn4, hcop_b, hsq_prod, hprod8, by omega,
      Or.inr ⟨h4m8, hbm8, hbp8, hprod15, hnpr⟩⟩

/-- **Proposition 24 (Unconditional Adjacent-Square Exclusion)**:
No `IsPowerfulTriple n` has two adjacent squares `(n - 1, n)` or `(n, n + 1)`. -/
theorem no_adjacent_squares_in_powerfulTriple {n : ℕ} (ht : IsPowerfulTriple n) :
    (∀ x y : ℕ, ¬ (n - 1 = x ^ 2 ∧ n = y ^ 2)) ∧
      (∀ x y : ℕ, ¬ (n = x ^ 2 ∧ n + 1 = y ^ 2)) := by
  obtain ⟨_, hn4, _, _, _⟩ := powerfulTriple_basic ht
  refine ⟨fun x _ ⟨hx, _⟩ => not_even_power_pred ht x 1 (le_refl 1) (by simpa using hx), ?_⟩
  rintro x y ⟨hx, hy⟩
  have hx2 : 2 ≤ x := by nlinarith
  have hy_gt : x + 1 ≤ y := by
    have : x ^ 2 < y ^ 2 := by omega
    nlinarith
  have hgap : (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy_gt 2
  nlinarith

/-- **Proposition 25 (Adjacent Pure Powers under Catalan / Mihăilescu)**:
Assuming `CatalanHypothesis`, no `IsPowerfulTriple n` contains two adjacent pure powers
`(n - 1, n)` or `(n, n + 1)`. -/
theorem no_adjacent_pure_powers_of_catalan (hcat : CatalanHypothesis)
    {n : ℕ} (ht : IsPowerfulTriple n) :
    ¬ (IsPurePower (n - 1) ∧ IsPurePower n) ∧
      ¬ (IsPurePower n ∧ IsPurePower (n + 1)) := by
  obtain ⟨h4n, hn4, _, _, _⟩ := powerfulTriple_basic ht
  constructor
  · rintro ⟨⟨x, p, hx, hp, hxp⟩, ⟨y, q, hy, hq, hyq⟩⟩
    have heq : x ^ p + 1 = y ^ q := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcat x y p q hx hy hp hq heq
    have hn9 : n = 9 := by norm_num at hyq; exact hyq
    omega
  · rintro ⟨⟨x, p, hx, hp, hxp⟩, ⟨y, q, hy, hq, hyq⟩⟩
    have heq : x ^ p + 1 = y ^ q := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcat x y p q hx hy hp hq heq
    have hn8 : n = 8 := by norm_num at hxp; exact hxp
    subst hn8
    have h7 : IsPowerful 7 := ht.2.1
    have h49 : 7 ^ 2 ∣ 7 := h7.2 7 (by decide) (dvd_refl 7)
    omega

/-! ## 3. Theorem 26: Squared-Powerful Iterated Fermat Descent & Sharp `r = 1` Guard -/

/-- **Theorem 26 (`squared_powerful_descent`)**:
If `m` is powerful and `(m ^ 2 - 1, m ^ 2, m ^ 2 + 1)` is a powerful triple, then `4 ∣ m`,
`4 ≤ m`, `m < m ^ 2`, `(m - 1, m, m + 1)` is already a strictly smaller powerful triple, and
`m ^ 2 + 1` is simultaneously powerful. -/
theorem squared_powerful_descent {m : ℕ} (hm : IsPowerful m)
    (ht : IsPowerfulTriple (m ^ 2)) :
    4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1) := by
  obtain ⟨h4m2, hm2_ge4, _, _, _⟩ := powerfulTriple_basic ht
  have h2m : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ m ^ 2)
  have h4m : 4 ∣ m := four_dvd_of_isPowerful_even hm h2m
  have hm4 : 4 ≤ m := by
    have hm1 : 1 ≤ m := hm.1
    omega
  have hm_lt : m < m ^ 2 := by nlinarith
  have hcop : Nat.Coprime (m - 1) (m + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (m - 1) (m + 1)
    have hgm1 : g ∣ m - 1 := Nat.gcd_dvd_left (m - 1) (m + 1)
    have hgp1 : g ∣ m + 1 := Nat.gcd_dvd_right (m - 1) (m + 1)
    have hg2 : g ∣ 2 := by
      have : m + 1 - (m - 1) = 2 := by omega
      rw [← this]
      exact Nat.dvd_sub hgp1 hgm1
    have hg_odd : ¬ 2 ∣ g := fun h2g => by
      have : 2 ∣ m - 1 := h2g.trans hgm1
      omega
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left (m + 1) (by omega)
    omega
  have hfac : m ^ 2 - 1 = (m - 1) * (m + 1) := by
    zify [show 1 ≤ m by omega, show 1 ≤ m ^ 2 by nlinarith]
    ring
  have hmp_pow : IsPowerful ((m - 1) * (m + 1)) := hfac ▸ ht.2.1
  obtain ⟨hm_sub1, hm_add1⟩ := (isPowerful_coprime_mul_iff hcop).mp hmp_pow
  exact ⟨h4m, hm4, hm_lt, ⟨by omega, hm_sub1, hm, hm_add1⟩, ht.2.2.2⟩

/-- **Unconditional Minimal-Middle Even-Power Exclusion (`minimal_powerfulTriple_ne_even_power`)**:
If `n` is the minimal middle of any powerful triple (`∀ n' < n, ¬ IsPowerfulTriple n'`), then
`n ≠ z ^ (2 * k)` for all `z : ℕ` and `k ≥ 2`. Descent to `z ^ k` is independent of Catalan
and complements the Pell-index restriction in Sayim (October 2026), Theorem I.5.4. -/
theorem minimal_powerfulTriple_ne_even_power {n : ℕ}
    (ht : IsPowerfulTriple n) (hmin : ∀ n' < n, ¬ IsPowerfulTriple n') :
    ∀ z k : ℕ, 2 ≤ k → n ≠ z ^ (2 * k) := by
  obtain ⟨_, hn4, _, _, _⟩ := powerfulTriple_basic ht
  intro z k hk heq
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [zero_pow (by omega)] at heq; omega
  rcases eq_or_ne z 1 with rfl | hz1
  · rw [one_pow] at heq; omega
  have hz2 : 2 ≤ z := by omega
  set m := z ^ k
  have hm_pow : IsPowerful m := isPowerful_pow (by omega) hk
  have hn_sq : n = m ^ 2 := by
    rw [heq]
    dsimp [m]
    rw [← pow_mul]
    ring_nf
  rw [hn_sq] at ht
  obtain ⟨_, _, hm_lt, htm, _⟩ := squared_powerful_descent hm_pow ht
  exact hmin m (hn_sq ▸ hm_lt) htm

/-- Exact characterization of `IsPowerful (2 ^ r * w)` for powerful `w`:
`2 ^ r * w` is powerful iff `r ≠ 1 ∨ 2 ∣ w`. -/
theorem isPowerful_two_pow_mul_iff {r w : ℕ} (hw : IsPowerful w) :
    IsPowerful (2 ^ r * w) ↔ r ≠ 1 ∨ 2 ∣ w := by
  constructor
  · intro hpow
    by_cases hr1 : r = 1
    · subst hr1
      right
      have h4 : 4 ∣ 2 ^ 1 * w := four_dvd_of_isPowerful_even hpow ⟨w, by ring⟩
      omega
    · exact Or.inl hr1
  · intro hcond
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using hw
    rcases hcond with hr1 | h2w
    · have hr2 : 2 ≤ r := by omega
      exact isPowerful_mul (isPowerful_pow (by norm_num) hr2) hw
    · have h4w : 4 ∣ w := four_dvd_of_isPowerful_even hw h2w
      refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hw.1, fun p hp hdvd => ?_⟩
      rcases hp.dvd_mul.mp hdvd with hp2r | hpw
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2r
        have hp_eq2 : p = 2 := ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp hp2).symm
        subst hp_eq2
        exact h4w.trans (dvd_mul_left w (2 ^ r))
      · exact (hw.2 p hp hpw).trans (dvd_mul_left w (2 ^ r))

/-- Exact necessary and sufficient condition for `m = 2 ^ r * w` (`w` powerful) to satisfy both
`IsPowerful m` and `4 ∣ m`: `2 ≤ r ∨ 2 ∣ w` (closing Stage `S2` audit item `R1`). -/
theorem isPowerful_and_four_dvd_two_pow_mul_iff {r w : ℕ} (hw : IsPowerful w) :
    (IsPowerful (2 ^ r * w) ∧ 4 ∣ 2 ^ r * w) ↔ 2 ≤ r ∨ 2 ∣ w := by
  rw [isPowerful_two_pow_mul_iff hw]
  constructor
  · rintro ⟨hr1_or, h4⟩
    by_cases hr2 : 2 ≤ r
    · exact Or.inl hr2
    · right
      rcases hr1_or with hr_ne1 | h2w
      · have hr0 : r = 0 := by omega
        subst hr0
        omega
      · exact h2w
  · intro h
    rcases h with hr2 | h2w
    · refine ⟨Or.inl (by omega), ?_⟩
      have h4_2r : 4 ∣ 2 ^ r := by
        show 2 ^ 2 ∣ 2 ^ r
        exact Nat.pow_dvd_pow 2 hr2
      exact h4_2r.trans (dvd_mul_right _ _)
    · refine ⟨Or.inr h2w, ?_⟩
      exact (four_dvd_of_isPowerful_even hw h2w).trans (dvd_mul_left _ _)

/-- **Theorem 29 (`four_pow_mul_sq_descent`)**:
Whenever `w` is powerful, `2 ≤ r ∨ 2 ∣ w`, and `4 ^ r * w ^ 2` is the middle of a powerful triple,
`2 ^ r * w < 4 ^ r * w ^ 2` is already a strictly smaller powerful triple with `4 ^ r * w ^ 2 + 1`
simultaneously powerful. -/
theorem four_pow_mul_sq_descent {r w : ℕ} (hw : IsPowerful w)
    (hcond : 2 ≤ r ∨ 2 ∣ w) (ht : IsPowerfulTriple (4 ^ r * w ^ 2)) :
    2 ^ r * w < 4 ^ r * w ^ 2 ∧ IsPowerfulTriple (2 ^ r * w) ∧
      IsPowerful (4 ^ r * w ^ 2 + 1) := by
  have hm_pow : IsPowerful (2 ^ r * w) :=
    ((isPowerful_and_four_dvd_two_pow_mul_iff hw).mpr hcond).1
  have hsq : 4 ^ r * w ^ 2 = (2 ^ r * w) ^ 2 := by
    have h4 : (4 : ℕ) ^ r = (2 ^ r) ^ 2 := by
      calc
        4 ^ r = (2 ^ 2) ^ r := by norm_num
        _ = 2 ^ (2 * r) := (pow_mul 2 2 r).symm
        _ = 2 ^ (r * 2) := by rw [mul_comm]
        _ = (2 ^ r) ^ 2 := pow_mul 2 r 2
    rw [h4, mul_pow]
  rw [hsq] at ht ⊢
  obtain ⟨_, _, hlt, htm, hp1⟩ := squared_powerful_descent hm_pow ht
  exact ⟨hlt, htm, hp1⟩

/-- **Sharp Boundary Guard (`r1_odd_w_counterexample`, Stage `S2` `R1`)**:
At `r = 1` with odd powerful `w = 9` (or `w = 49`), `w` is powerful while `2 ^ 1 * w` (`18`, `98`)
has `v_2 = 1` (`2 ∣ 18 ∧ ¬ 4 ∣ 18`) and is NOT powerful, proving `2 ≤ r ∨ 2 ∣ w` is strictly sharp. -/
theorem r1_odd_w_counterexample :
    IsPowerful 9 ∧ ¬ IsPowerful (2 ^ 1 * 9) ∧
      IsPowerful 49 ∧ ¬ IsPowerful (2 ^ 1 * 49) := by
  have h9 : IsPowerful 9 := by
    have : 9 = 3 ^ 2 := by norm_num
    rw [this]
    exact isPowerful_pow (by norm_num) (by norm_num)
  have h49 : IsPowerful 49 := by
    have : 49 = 7 ^ 2 := by norm_num
    rw [this]
    exact isPowerful_pow (by norm_num) (by norm_num)
  have hn18 : ¬ IsPowerful (2 ^ 1 * 9) := by
    intro h18
    have h4 : 4 ∣ 18 := four_dvd_of_isPowerful_even h18 (by decide)
    omega
  have hn98 : ¬ IsPowerful (2 ^ 1 * 49) := by
    intro h98
    have h4 : 4 ∣ 98 := four_dvd_of_isPowerful_even h98 (by decide)
    omega
  exact ⟨h9, hn18, h49, hn98⟩

/-! ## 4. Non-Existence & Unconditional Outer-Kernel Formulations -/

/-- No natural number `n` not divisible by `4` is the middle of a powerful triple. -/
theorem no_powerfulTriple_not_four_dvd {n : ℕ} (h : ¬ 4 ∣ n) :
    ¬ IsPowerfulTriple n :=
  fun ht => h (powerfulTriple_basic ht).1

/-- **Unconditional Mod-8 Outer-Kernel Split (`outer_powerful_mod8_split`)**:
For any integer `n ≥ 4` with `4 ∣ n` and canonical outer decompositions
`n - 1 = a_m ^ 2 * b_m ^ 3` and `n + 1 = a_p ^ 2 * b_p ^ 3` (`Squarefree b_m`, `Squarefree b_p`),
`(n - 1, n, n + 1)` are pairwise coprime, `b_m` and `b_p` are coprime with
`Squarefree (b_m * b_p)`, `(b_m * b_p) % 8 = 7`, `7 ≤ b_m * b_p`, `n - 1 ≠ y ^ (2 * r)` for all
`r ≥ 1`, and either `8 ∣ n` (Case A: `(b_m, b_p) ≡ (7, 1) mod 8`, `7 ≤ b_m`) or `n % 8 = 4`
(Case B: `(b_m, b_p) ≡ (3, 5) mod 8`, `15 ≤ b_m * b_p`, composite, and `n + 1 ≠ y ^ (2 * r)`). -/
theorem outer_powerful_mod8_split {n a_m b_m a_p b_p : ℕ}
    (hn4 : 4 ≤ n) (h4n : 4 ∣ n)
    (hsq_m : Squarefree b_m) (hsq_p : Squarefree b_p)
    (hm_eq : n - 1 = a_m ^ 2 * b_m ^ 3) (hp_eq : n + 1 = a_p ^ 2 * b_p ^ 3) :
    Nat.Coprime (n - 1) (n + 1) ∧ Nat.Coprime (n - 1) n ∧ Nat.Coprime n (n + 1) ∧
      Nat.Coprime b_m b_p ∧ Squarefree (b_m * b_p) ∧
      (b_m * b_p) % 8 = 7 ∧ 7 ≤ b_m * b_p ∧
      (∀ y r : ℕ, 1 ≤ r → n - 1 ≠ y ^ (2 * r)) ∧
      ((8 ∣ n ∧ b_m % 8 = 7 ∧ b_p % 8 = 1 ∧ 7 ≤ b_m) ∨
       (n % 8 = 4 ∧ b_m % 8 = 3 ∧ b_p % 8 = 5 ∧ 3 ≤ b_m ∧ 5 ≤ b_p ∧
        15 ≤ b_m * b_p ∧ ¬ Nat.Prime (b_m * b_p) ∧
        ∀ y r : ℕ, 1 ≤ r → n + 1 ≠ y ^ (2 * r))) := by
  have hcop_m1_n : Nat.Coprime (n - 1) n := by
    have : n = (n - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_n_p1 : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_m1_p1 : Nat.Coprime (n - 1) (n + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (n - 1) (n + 1)
    have hg_m1 : g ∣ n - 1 := Nat.gcd_dvd_left (n - 1) (n + 1)
    have hg_p1 : g ∣ n + 1 := Nat.gcd_dvd_right (n - 1) (n + 1)
    have hg_2 : g ∣ 2 := by
      have hdiff : n + 1 - (n - 1) = 2 := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hg_p1 hg_m1
    have hg_odd : ¬ 2 ∣ g := by
      intro h2g
      have : 2 ∣ n - 1 := h2g.trans hg_m1
      omega
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left (n + 1) (by omega)
    omega
  have hcop_b : Nat.Coprime b_m b_p := by
    have hdvd_m : b_m ∣ n - 1 := by
      rw [hm_eq]; exact (dvd_pow_self b_m (by norm_num)).trans (dvd_mul_left _ _)
    have hdvd_p : b_p ∣ n + 1 := by
      rw [hp_eq]; exact (dvd_pow_self b_p (by norm_num)).trans (dvd_mul_left _ _)
    exact hcop_m1_p1.coprime_dvd_left hdvd_m |>.coprime_dvd_right hdvd_p
  have hsq_prod : Squarefree (b_m * b_p) := (Nat.squarefree_mul hcop_b).mpr ⟨hsq_m, hsq_p⟩
  have hm_odd : Odd (n - 1) := by rw [Nat.odd_iff]; omega
  have hp_odd : Odd (n + 1) := by rw [Nat.odd_iff]; omega
  obtain ⟨_, _, hbm_mod⟩ := odd_sq_mul_cube_mod_eight hm_odd hm_eq
  obtain ⟨_, _, hbp_mod⟩ := odd_sq_mul_cube_mod_eight hp_odd hp_eq
  have hnot_even_m1 : ∀ y r : ℕ, 1 ≤ r → n - 1 ≠ y ^ (2 * r) := by
    intro y r _ heq
    have hmod4 : (n - 1) % 4 = 3 := by omega
    have hsq : y ^ (2 * r) = (y ^ r) ^ 2 := by rw [pow_mul']
    rw [heq, hsq] at hmod4
    set x := y ^ r
    have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hsq_mod : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [sq, Nat.mul_mod]
    rcases hx4 with h | h | h | h <;> rw [hsq_mod, h] at hmod4 <;> omega
  have hsplit8 : 8 ∣ n ∨ n % 8 = 4 := by omega
  rcases hsplit8 with h8 | h4m8
  · have hm8 : (n - 1) % 8 = 7 := by omega
    have hp8 : (n + 1) % 8 = 1 := by omega
    have hbm8 : b_m % 8 = 7 := by omega
    have hbp8 : b_p % 8 = 1 := by omega
    have hprod8 : (b_m * b_p) % 8 = 7 := by rw [Nat.mul_mod, hbm8, hbp8]
    exact ⟨hcop_m1_p1, hcop_m1_n, hcop_n_p1, hcop_b, hsq_prod, hprod8, by omega,
      hnot_even_m1, Or.inl ⟨h8, hbm8, hbp8, by omega⟩⟩
  · have hm8 : (n - 1) % 8 = 3 := by omega
    have hp8 : (n + 1) % 8 = 5 := by omega
    have hbm8 : b_m % 8 = 3 := by omega
    have hbp8 : b_p % 8 = 5 := by omega
    have hbm3 : 3 ≤ b_m := by omega
    have hbp5 : 5 ≤ b_p := by omega
    have hprod8 : (b_m * b_p) % 8 = 7 := by rw [Nat.mul_mod, hbm8, hbp8]
    have hprod15 : 15 ≤ b_m * b_p := Nat.mul_le_mul hbm3 hbp5
    have hnot_prime : ¬ Nat.Prime (b_m * b_p) := by
      intro hpr
      rcases (Nat.prime_mul_iff.mp hpr) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hnot_even_p1 : ∀ y r : ℕ, 1 ≤ r → n + 1 ≠ y ^ (2 * r) := by
      intro y r _ heq
      have hsq : y ^ (2 * r) = (y ^ r) ^ 2 := by rw [pow_mul']
      rw [heq, hsq] at hp8
      set x := y ^ r
      have hx8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
          x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
      have hsq_mod : x ^ 2 % 8 = (x % 8) * (x % 8) % 8 := by rw [sq, Nat.mul_mod]
      rcases hx8 with h | h | h | h | h | h | h | h <;> rw [hsq_mod, h] at hp8 <;> omega
    exact ⟨hcop_m1_p1, hcop_m1_n, hcop_n_p1, hcop_b, hsq_prod, hprod8, by omega,
      hnot_even_m1, Or.inr ⟨h4m8, hbm8, hbp8, hbm3, hbp5, hprod15, hnot_prime, hnot_even_p1⟩⟩

/-- No natural number `n` whose predecessor `n - 1` is an even power `y ^ (2 * r)` of a natural
number `y` (`r ≥ 1`) is the middle of a powerful triple. -/
theorem no_even_power_pred_powerfulTriple {n y r : ℕ} (hr : 1 ≤ r) (heq : n - 1 = y ^ (2 * r)) :
    ¬ IsPowerfulTriple n :=
  fun ht => not_even_power_pred ht y r hr heq

/-- No natural number `n` where either `(n - 1, n)` or `(n, n + 1)` are both squares is the middle
of a powerful triple (unconditional adjacent-square exclusion). -/
theorem no_adjacent_squares_powerfulTriple {n x y : ℕ}
    (hadj : (n - 1 = x ^ 2 ∧ n = y ^ 2) ∨ (n = x ^ 2 ∧ n + 1 = y ^ 2)) :
    ¬ IsPowerfulTriple n := by
  intro ht
  rcases hadj with h | h
  · exact (no_adjacent_squares_in_powerfulTriple ht).1 x y h
  · exact (no_adjacent_squares_in_powerfulTriple ht).2 x y h

/-- Assuming `CatalanHypothesis` (Mihăilescu 2004), no natural number `n` where either
`(n - 1, n)` or `(n, n + 1)` are both pure powers is the middle of a powerful triple. -/
theorem no_adjacent_pure_powers_of_catalan_elim (hcat : CatalanHypothesis) {n : ℕ}
    (hadj : (IsPurePower (n - 1) ∧ IsPurePower n) ∨ (IsPurePower n ∧ IsPurePower (n + 1))) :
    ¬ IsPowerfulTriple n := by
  intro ht
  rcases hadj with h | h
  · exact (no_adjacent_pure_powers_of_catalan hcat ht).1 h
  · exact (no_adjacent_pure_powers_of_catalan hcat ht).2 h

/-- Squared-powerful descent in non-existence form: if `m` is powerful and does not already satisfy
`4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1)`, then `m ^ 2` is not the
middle of a powerful triple. -/
theorem no_squared_powerfulTriple_of_not_smaller {m : ℕ} (hm : IsPowerful m)
    (hno : ¬ (4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1))) :
    ¬ IsPowerfulTriple (m ^ 2) :=
  fun ht => hno (squared_powerful_descent hm ht)

/-- Descent excludes `z ^ (2 * k)` (`k ≥ 2`) as a least powerful triple center. This complements
Sayim (2026), Theorem I.5.4, on the Pell index of square-type middles at any center. -/
theorem no_minimal_powerfulTriple_even_power {n z k : ℕ}
    (hmin : ∀ n' < n, ¬ IsPowerfulTriple n') (hk : 2 ≤ k) (heq : n = z ^ (2 * k)) :
    ¬ IsPowerfulTriple n :=
  fun ht => minimal_powerfulTriple_ne_even_power ht hmin z k hk heq

/-- Exact `4 ^ r * w ^ 2` squared-powerful descent in non-existence form: when `w` is powerful and
`2 ≤ r ∨ 2 ∣ w`, if `2 ^ r * w` is not already a strictly smaller powerful triple with
`IsPowerful (4 ^ r * w ^ 2 + 1)`, then `4 ^ r * w ^ 2` is not the middle of a powerful triple. -/
theorem no_four_pow_mul_sq_powerfulTriple_of_not_smaller {r w : ℕ} (hw : IsPowerful w)
    (hcond : 2 ≤ r ∨ 2 ∣ w)
    (hno : ¬ (2 ^ r * w < 4 ^ r * w ^ 2 ∧ IsPowerfulTriple (2 ^ r * w) ∧
      IsPowerful (4 ^ r * w ^ 2 + 1))) :
    ¬ IsPowerfulTriple (4 ^ r * w ^ 2) :=
  fun ht => hno (four_pow_mul_sq_descent hw hcond ht)

end ErdosMollinWalsh

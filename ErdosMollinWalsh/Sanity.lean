/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosMollinWalsh

import Mathlib.Tactic

/-!
# Sanity Tests & Kernel-Bound Non-Vacuity Witnesses (`ErdosMollinWalsh.Sanity`)

Named theorems only (no `example`), zero `sorry`, zero `native_decide`, standard axioms only.
1. Affirmative and negative (mutant-rejecting) definition tests for every public non-closed
   definition in `Challenge.lean` (`IsPowerfulPoly`, `P_4_3`, `Delta_4_3`, `IsPowerful`,
   `IsPowerfulTriple`, `IsPurePower`, `chebT`, `chebU`, `rad`, `radPrimeToD`,
   `isLocalNonVpOne`, `localAdmissible`, `oddLocalDensity`).
2. Exact kernel-bound non-vacuity witnesses (`∃ ..., True`) for all 49 binder-bearing compared
   theorems in `Challenge.lean` (including the exact `(7, 6)` odd-degree polynomial witness for
   `wronskian_coprime_powerful_3ap_odd_deg_delta`, the Case A `n = 130576328` witness for
   `outer_powerful_mod8_split`, and the cited-hypothesis-stripped witness `n = 9` for
   `no_adjacent_pure_powers_of_catalan_elim`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace ErdosMollinWalsh.Sanity

open ErdosMollinWalsh Polynomial

/-! ## 1. Affirmative and Negative Definition Tests (100% of `Challenge.lean` Surface) -/

/-! ### `IsPowerfulPoly` -/

theorem isPowerfulPoly_X_sq : IsPowerfulPoly ((X : ℂ[X]) ^ 2) :=
  isPowerfulPoly_pow X_ne_zero (le_refl 2)

theorem not_isPowerfulPoly_zero : ¬ IsPowerfulPoly (0 : ℂ[X]) :=
  fun h => h.1 rfl

theorem not_isPowerfulPoly_X : ¬ IsPowerfulPoly (X : ℂ[X]) := by
  intro h
  have h2 : 2 ≤ (X : ℂ[X]).natDegree := two_le_natDegree_of_isPowerfulPoly h (by simp)
  have h1 : (X : ℂ[X]).natDegree = 1 := natDegree_X
  omega

/-! ### `P_4_3` and `Delta_4_3` -/

theorem P_4_3_eval_zero : P_4_3.eval 0 = 1 := by
  unfold P_4_3
  simp only [eval_pow, eval_add, eval_X, eval_one]
  norm_num

theorem P_4_3_ne_zero : P_4_3 ≠ 0 := by
  intro h
  have := congr_arg (Polynomial.eval 0) h
  rw [P_4_3_eval_zero, eval_zero] at this
  exact one_ne_zero this

theorem Delta_4_3_eval_two : Delta_4_3.eval 2 = 24 := by
  unfold Delta_4_3
  have h4 : (4 : ℤ[X]) = C 4 := rfl
  rw [h4]
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  norm_num

theorem Delta_4_3_ne_zero : Delta_4_3 ≠ 0 := by
  intro h
  have := congr_arg (Polynomial.eval 2) h
  rw [Delta_4_3_eval_two, eval_zero] at this
  norm_num at this

/-! ### `IsPowerful` -/

theorem isPowerful_eight : IsPowerful 8 := by
  have : (8 : ℕ) = 2 ^ 3 := by decide
  rw [this]
  exact isPowerful_pow (by decide) (by decide)

theorem isPowerful_nine : IsPowerful 9 := by
  have : (9 : ℕ) = 3 ^ 2 := by decide
  rw [this]
  exact isPowerful_pow (by decide) (by decide)

theorem not_isPowerful_zero : ¬ IsPowerful 0 := by
  intro h; have := h.1; omega

theorem not_isPowerful_seven : ¬ IsPowerful 7 := by
  intro h
  have hp7 : Nat.Prime 7 := (prime_of_checkOddPrime (q := 7) (blocks := 1) (by decide)).1
  have h49 : 7 ^ 2 ∣ 7 := h.2 7 hp7 (dvd_refl 7)
  have hle : 7 ^ 2 ≤ 7 := Nat.le_of_dvd (by norm_num) h49
  omega

/-! ### `IsPowerfulTriple` -/

theorem isPowerfulTriple_eight_iff : IsPowerfulTriple 8 ↔ IsPowerful 7 := by
  constructor
  · intro ht; exact ht.2.1
  · intro h7
    exact ⟨by decide, h7, isPowerful_eight, isPowerful_nine⟩

theorem not_isPowerfulTriple_zero : ¬ IsPowerfulTriple 0 := by
  intro ht; have := ht.1; omega

theorem not_isPowerfulTriple_eight : ¬ IsPowerfulTriple 8 :=
  fun ht => not_isPowerful_seven (isPowerfulTriple_eight_iff.mp ht)

/-! ### `IsPurePower` -/

theorem isPurePower_eight : IsPurePower 8 :=
  ⟨2, 3, by decide, by decide, by decide⟩

theorem isPurePower_nine : IsPurePower 9 :=
  ⟨3, 2, by decide, by decide, by decide⟩

theorem not_isPurePower_one : ¬ IsPurePower 1 := by
  rintro ⟨x, p, hx, hp, heq⟩
  have h4 : 4 ≤ x ^ p := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      _ ≤ x ^ p := Nat.pow_le_pow_right (by omega) hp
  omega

theorem not_isPurePower_six : ¬ IsPurePower 6 := by
  rintro ⟨x, p, hx, hp, heq⟩
  have h2 : 2 ≤ x := hx
  by_cases hx2 : x = 2
  · subst hx2
    by_cases hp2 : p = 2
    · subst hp2; norm_num at heq
    · have hp3 : 3 ≤ p := by omega
      have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
      norm_num at h8; omega
  · have hx3 : 3 ≤ x := by omega
    have h9 : 3 ^ 2 ≤ x ^ p := by
      calc
        3 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx3 2
        _ ≤ x ^ p := Nat.pow_le_pow_right (by omega) hp
    norm_num at h9; omega

/-! ### `chebT` and `chebU` -/

theorem chebT_two_four : chebT 2 4 = 31 := by decide

theorem chebT_two_four_ne_zero : chebT 2 4 ≠ 0 := by decide

theorem chebU_two_four : chebU 2 4 = 8 := by decide

theorem chebU_two_four_ne_zero : chebU 2 4 ≠ 0 := by decide

/-! ### `rad` and `radPrimeToD` -/

theorem rad_six : rad 6 = 6 := by
  have h : rad (2 * 3) = 2 * 3 := by
    rw [rad_mul_of_coprime (by decide) (by decide) (by decide),
      rad_of_squarefree Nat.prime_two.squarefree,
      rad_of_squarefree Nat.prime_three.squarefree]
  exact h

theorem rad_twelve : rad 12 = 6 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
  rw [h12, rad_mul_of_coprime (by decide) (by decide) (by decide),
    rad_pow (by decide), rad_of_squarefree Nat.prime_two.squarefree,
    rad_of_squarefree Nat.prime_three.squarefree]

theorem rad_twelve_ne_twelve : rad 12 ≠ 12 := by
  rw [rad_twelve]; decide

theorem radPrimeToD_one_two : radPrimeToD 1 2 = 1 := by
  simp [radPrimeToD]

theorem radPrimeToD_one_two_ne_zero : radPrimeToD 1 2 ≠ 0 := by
  rw [radPrimeToD_one_two]; decide

theorem radPrimeToD_three_two : radPrimeToD 3 2 = 3 := by
  have h := rad_d_cube_mul_m_sq (d := 2) (m := 3) (by decide) Nat.prime_two.squarefree (by decide)
  have h72 : rad (2 ^ 3 * 3 ^ 2) = 6 := by
    rw [rad_mul_of_coprime (by decide) (by decide) (by decide),
      rad_pow (by decide), rad_pow (by decide),
      rad_of_squarefree Nat.prime_two.squarefree,
      rad_of_squarefree Nat.prime_three.squarefree]
  rw [h72] at h
  omega

theorem radPrimeToD_three_two_ne_one : radPrimeToD 3 2 ≠ 1 := by
  rw [radPrimeToD_three_two]; decide

/-! ### `isLocalNonVpOne`, `localAdmissible`, and `oddLocalDensity` -/

theorem isLocalNonVpOne_two_four : isLocalNonVpOne 2 4 = true := by decide

theorem isLocalNonVpOne_two_six_ne_true : isLocalNonVpOne 2 6 ≠ true := by decide

theorem localAdmissible_two_two_card : (localAdmissible 2 2).card = 1 := by
  simpa using (hensel_local_count_two (le_refl 2)).1

theorem localAdmissible_two_two_card_ne_two : (localAdmissible 2 2).card ≠ 2 := by
  rw [localAdmissible_two_two_card]; decide

theorem oddLocalDensity_three : oddLocalDensity 3 = 1 / 3 := by
  unfold oddLocalDensity; norm_num

theorem oddLocalDensity_three_ne_one : oddLocalDensity 3 ≠ 1 := by
  rw [oddLocalDensity_three]; norm_num

/-! ## 2. Exact Kernel-Bound Non-Vacuity Witnesses (All 49 Binder-Bearing Compared Theorems) -/

/-! ### Group A: Polynomial Wronskian Barrier -/

theorem isPowerfulPoly_iff_forall_irreducible_sq_dvd_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : K[X]), True :=
  ⟨ℂ, inferInstance, inferInstance, 1, trivial⟩

theorem isPowerfulPoly_map_algebraMap_iff_nonvacuous :
    ∃ (K L : Type) (_ : Field K) (_ : CharZero K) (_ : Field L) (_ : Algebra K L)
      (_ : IsAlgClosed L) (_ : K[X]), True :=
  ⟨ℚ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, trivial⟩

theorem isPowerfulPoly_map_intCast_iff_primitive_sq_dvd_nonvacuous :
    ∃ (_ : ℤ[X]), True :=
  ⟨1, trivial⟩

theorem no_two_powerful_constant_shifts_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (P : K[X]) (_ : 1 ≤ P.natDegree) (c₁ c₂ : K) (_ : c₁ ≠ c₂), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, (X : ℂ[X]), by simp, 0, 1, zero_ne_one, trivial⟩

theorem no_powerful_consecutive_poly_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (P : K[X]) (_ : 1 ≤ P.natDegree), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, (X : ℂ[X]), by simp, trivial⟩

theorem no_powerful_consecutive_int_poly_nonvacuous :
    ∃ (P : ℤ[X]) (_ : 1 ≤ P.natDegree), True :=
  ⟨(X : ℤ[X]), by simp, trivial⟩

theorem no_powerful_triple_int_poly_nonvacuous :
    ∃ (P : ℤ[X]) (_ : 1 ≤ P.natDegree), True :=
  ⟨(X : ℤ[X]), by simp, trivial⟩

theorem wronskian_coprime_powerful_3ap_bound_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (P Δ : K[X])
      (_ : IsCoprime P Δ) (_ : Δ ≠ 0) (_ : Δ.natDegree < P.natDegree)
      (_ : IsPowerfulPoly (P - Δ)) (_ : IsPowerfulPoly P) (_ : IsPowerfulPoly (P + Δ)), True := by
  have hw := sharp_4_3_wronskian_witness
  set PC := P_4_3.map (Int.castRingHom ℂ)
  set ΔC := Δ_4_3.map (Int.castRingHom ℂ)
  have hΔ0 : ΔC ≠ 0 := by
    intro h0
    have hdeg : ΔC.natDegree = 3 := hw.2.1
    rw [h0, natDegree_zero] at hdeg
    omega
  have hdlt : ΔC.natDegree < PC.natDegree := by
    have h1 : PC.natDegree = 4 := hw.1
    have h2 : ΔC.natDegree = 3 := hw.2.1
    omega
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, PC, ΔC,
    isCoprime_P_4_3_Δ_4_3_complex, hΔ0, hdlt,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2, trivial⟩

theorem wronskian_coprime_powerful_3ap_deg_delta_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (P Δ : K[X])
      (_ : IsCoprime P Δ) (_ : Δ ≠ 0) (_ : Δ.natDegree < P.natDegree)
      (_ : IsPowerfulPoly (P - Δ)) (_ : IsPowerfulPoly P) (_ : IsPowerfulPoly (P + Δ)), True :=
  wronskian_coprime_powerful_3ap_bound_nonvacuous

theorem wronskian_coprime_powerful_3ap_odd_deg_delta_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (P Δ : K[X])
      (_ : IsCoprime P Δ) (_ : Δ ≠ 0) (_ : Δ.natDegree < P.natDegree)
      (_ : Odd P.natDegree)
      (_ : IsPowerfulPoly (P - Δ)) (_ : IsPowerfulPoly P) (_ : IsPowerfulPoly (P + Δ)), True := by
  set P : ℂ[X] := (X : ℂ[X]) ^ 3 * (9 * X ^ 2 + 7) ^ 2
  set Δ : ℂ[X] := 189 * (X : ℂ[X]) ^ 6 + 42 * X ^ 4 + 21 * X ^ 2 + 4
  have hP_exp : P = 81 * X ^ 7 + 126 * X ^ 5 + 49 * X ^ 3 := by dsimp [P]; ring
  have hP_c7 : P.coeff 7 = 81 := by
    rw [hP_exp]
    simp [coeff_X_pow]
  have hP_deg : P.natDegree = 7 := by
    have hle : P.natDegree ≤ 7 := by rw [hP_exp]; compute_degree!
    have hge : 7 ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hP_c7]; norm_num)
    omega
  have hΔ_c6 : Δ.coeff 6 = 189 := by
    have h4 : (4 : ℂ[X]) = C 4 := rfl
    dsimp [Δ]
    rw [h4]
    simp [coeff_X_pow]
  have hΔ_deg : Δ.natDegree = 6 := by
    have hle : Δ.natDegree ≤ 6 := by dsimp [Δ]; compute_degree!
    have hge : 6 ≤ Δ.natDegree := le_natDegree_of_ne_zero (by rw [hΔ_c6]; norm_num)
    omega
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    have hc : Δ.coeff 6 = 0 := by rw [h0, coeff_zero]
    rw [hΔ_c6] at hc
    norm_num at hc
  have hdlt : Δ.natDegree < P.natDegree := by omega
  have hodd : Odd P.natDegree := ⟨3, by omega⟩
  have hcop : IsCoprime P Δ := by
    refine ⟨C (32768 : ℂ)⁻¹ * (257985 * X ^ 5 + 18963 * X ^ 3 + 24108 * X),
      C (32768 : ℂ)⁻¹ * (-110565 * X ^ 6 - 155547 * X ^ 4 - 43008 * X ^ 2 + 8192), ?_⟩
    have hbez : (257985 * (X : ℂ[X]) ^ 5 + 18963 * X ^ 3 + 24108 * X) * P +
        (-110565 * X ^ 6 - 155547 * X ^ 4 - 43008 * X ^ 2 + 8192) * Δ = C 32768 := by
      have h32768 : (C 32768 : ℂ[X]) = 32768 := rfl
      rw [h32768]; dsimp [P, Δ]; ring
    calc
      C (32768 : ℂ)⁻¹ * (257985 * X ^ 5 + 18963 * X ^ 3 + 24108 * X) * P +
          C (32768 : ℂ)⁻¹ * (-110565 * X ^ 6 - 155547 * X ^ 4 - 43008 * X ^ 2 + 8192) * Δ
          = C (32768 : ℂ)⁻¹ * ((257985 * X ^ 5 + 18963 * X ^ 3 + 24108 * X) * P +
              (-110565 * X ^ 6 - 155547 * X ^ 4 - 43008 * X ^ 2 + 8192) * Δ) := by ring
      _ = C (32768 : ℂ)⁻¹ * C 32768 := by rw [hbez]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ (by norm_num), C_1]
  have hm1 : IsPowerfulPoly (P - Δ) := by
    have hsub : P - Δ = (9 * (X : ℂ[X]) ^ 2 + 3 * X + 2) ^ 2 * (X - 1) ^ 3 := by
      dsimp [P, Δ]; ring
    rw [hsub]
    refine isPowerfulPoly_sq_mul_cube ?_ ?_
    · intro h0
      have h2 : (2 : ℂ[X]) = C 2 := rfl
      rw [h2] at h0
      have hc : (9 : ℂ) = 0 := by
        simpa [coeff_X_pow, coeff_X, coeff_C] using congr_arg (fun Q : ℂ[X] => Q.coeff 2) h0
      norm_num at hc
    · intro h0
      have hc : (1 : ℂ) = 0 := by
        simpa [coeff_X, coeff_one] using congr_arg (fun Q : ℂ[X] => Q.coeff 1) h0
      exact one_ne_zero hc
  have h0 : IsPowerfulPoly P := by
    have hP_fac : P = (9 * (X : ℂ[X]) ^ 2 + 7) ^ 2 * X ^ 3 := by dsimp [P]; ring
    rw [hP_fac]
    refine isPowerfulPoly_sq_mul_cube ?_ X_ne_zero
    intro h0
    have h7 : (7 : ℂ[X]) = C 7 := rfl
    rw [h7] at h0
    have hc : (9 : ℂ) = 0 := by
      simpa [coeff_X_pow, coeff_C] using congr_arg (fun Q : ℂ[X] => Q.coeff 2) h0
    norm_num at hc
  have hp1 : IsPowerfulPoly (P + Δ) := by
    have hadd : P + Δ = (9 * (X : ℂ[X]) ^ 2 - 3 * X + 2) ^ 2 * (X + 1) ^ 3 := by
      dsimp [P, Δ]; ring
    rw [hadd]
    refine isPowerfulPoly_sq_mul_cube ?_ ?_
    · intro h0
      have h2 : (2 : ℂ[X]) = C 2 := rfl
      rw [h2] at h0
      have hc : (9 : ℂ) = 0 := by
        simpa [coeff_X_pow, coeff_X, coeff_C] using congr_arg (fun Q : ℂ[X] => Q.coeff 2) h0
      norm_num at hc
    · intro h0
      have hc : (1 : ℂ) = 0 := by
        simpa [coeff_X, coeff_one] using congr_arg (fun Q : ℂ[X] => Q.coeff 1) h0
      exact one_ne_zero hc
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, P, Δ,
    hcop, hΔ0, hdlt, hodd, hm1, h0, hp1, trivial⟩

theorem no_coprime_powerful_3ap_deg_1_2_3_5_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (P Δ : K[X])
      (_ : IsCoprime P Δ) (_ : Δ ≠ 0) (_ : Δ.natDegree < P.natDegree)
      (_ : P.natDegree = 1 ∨ P.natDegree = 2 ∨ P.natDegree = 3 ∨ P.natDegree = 5), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, (X : ℂ[X]), (1 : ℂ[X]),
    ⟨0, 1, by simp⟩, one_ne_zero, by simp, Or.inl (by simp), trivial⟩

theorem wronskian_coprime_powerful_kap_le_three_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (P Δ : K[X]) (k : ℕ)
      (_ : IsCoprime P Δ) (_ : Δ ≠ 0) (_ : Δ.natDegree < P.natDegree)
      (_ : ∀ j : ℕ, j < k → IsPowerfulPoly (P + C (j : K) * Δ)), True := by
  have hw := sharp_4_3_wronskian_witness
  set PC := P_4_3.map (Int.castRingHom ℂ)
  set ΔC := Δ_4_3.map (Int.castRingHom ℂ)
  set P0 := PC - ΔC
  have hcop : IsCoprime P0 ΔC := by
    rcases isCoprime_P_4_3_Δ_4_3_complex with ⟨u, v, huv⟩
    exact ⟨u, v + u, by dsimp [P0]; linear_combination huv⟩
  have hΔ0 : ΔC ≠ 0 := by
    intro h0
    have hdeg : ΔC.natDegree = 3 := hw.2.1
    rw [h0, natDegree_zero] at hdeg
    omega
  have hP0_deg : P0.natDegree = 4 := by
    have h1 : PC.natDegree = 4 := hw.1
    have h2 : ΔC.natDegree = 3 := hw.2.1
    have hrew : P0 = PC + C (-1 : ℂ) * ΔC := by
      dsimp [P0]
      rw [map_neg, map_one]
      ring
    rw [hrew, natDegree_add_eq_left_of_natDegree_lt
      ((natDegree_C_mul_le (-1 : ℂ) ΔC).trans_lt (by omega : ΔC.natDegree < PC.natDegree)), h1]
  have hdlt : ΔC.natDegree < P0.natDegree := by
    have h2 : ΔC.natDegree = 3 := hw.2.1
    omega
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, P0, ΔC, 3, hcop, hΔ0, hdlt, ?_, trivial⟩
  intro j hj
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj3 with rfl | rfl | rfl
  · simpa [P0] using hw.2.2.2.2.2.2.1
  · simpa [P0] using hw.2.2.2.2.2.2.2.1
  · have h2 : P0 + C ((2 : ℕ) : ℂ) * ΔC = PC + ΔC := by
      have hc2 : (C ((2 : ℕ) : ℂ) : ℂ[X]) = 2 := by
        simp only [Nat.cast_ofNat, map_ofNat]
      rw [hc2]; dsimp [P0]; ring
    rw [h2]
    exact hw.2.2.2.2.2.2.2.2

theorem no_four_term_coprime_powerful_poly_ap_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (P Δ : K[X])
      (_ : IsCoprime P Δ) (_ : Δ ≠ 0) (_ : Δ.natDegree < P.natDegree), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, (X : ℂ[X]), (1 : ℂ[X]),
    ⟨0, 1, by simp⟩, one_ne_zero, by simp, trivial⟩

/-! ### Group B: 2-Adic / Mod-8 Split & Squared-Powerful Descent -/

theorem isPowerful_iff_exists_sq_mul_cube_squarefree_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨1, trivial⟩

theorem sq_mul_cube_squarefree_unique_nonvacuous :
    ∃ (a₁ b₁ a₂ b₂ : ℕ) (_ : 1 ≤ a₁) (_ : 1 ≤ b₁) (_ : Squarefree b₁)
      (_ : 1 ≤ a₂) (_ : 1 ≤ b₂) (_ : Squarefree b₂)
      (_ : a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3), True :=
  ⟨1, 1, 1, 1, le_refl 1, le_refl 1, squarefree_one, le_refl 1, le_refl 1, squarefree_one, rfl,
    trivial⟩

theorem no_powerfulTriple_not_four_dvd_nonvacuous :
    ∃ (n : ℕ) (_ : ¬ 4 ∣ n), True :=
  ⟨1, fun h => by have := Nat.le_of_dvd (by norm_num) h; omega, trivial⟩

theorem outer_powerful_mod8_split_nonvacuous :
    ∃ (n a_m b_m a_p b_p : ℕ) (_ : 4 ≤ n) (_ : 4 ∣ n)
      (_ : Squarefree b_m) (_ : Squarefree b_p)
      (_ : n - 1 = a_m ^ 2 * b_m ^ 3) (_ : n + 1 = a_p ^ 2 * b_p ^ 3), True :=
  ⟨130576328, 617, 7, 11427, 1, by norm_num, ⟨32644082, by norm_num⟩,
    (prime_of_checkOddPrime (q := 7) (blocks := 1) (by decide)).1.squarefree,
    squarefree_one, by norm_num, by norm_num, trivial⟩

theorem no_even_power_pred_powerfulTriple_nonvacuous :
    ∃ (n y r : ℕ) (_ : 1 ≤ r) (_ : n - 1 = y ^ (2 * r)), True :=
  ⟨2, 1, 1, le_refl 1, by decide, trivial⟩

theorem no_adjacent_squares_powerfulTriple_nonvacuous :
    ∃ (n x y : ℕ) (_ : (n - 1 = x ^ 2 ∧ n = y ^ 2) ∨ (n = x ^ 2 ∧ n + 1 = y ^ 2)), True :=
  ⟨1, 0, 1, Or.inl ⟨by decide, by decide⟩, trivial⟩

theorem no_adjacent_pure_powers_of_catalan_elim_nonvacuous :
    ∃ (n : ℕ) (_ : (IsPurePower (n - 1) ∧ IsPurePower n) ∨
      (IsPurePower n ∧ IsPurePower (n + 1))), True :=
  ⟨9, Or.inl ⟨isPurePower_eight, isPurePower_nine⟩, trivial⟩

theorem no_squared_powerfulTriple_of_not_smaller_nonvacuous :
    ∃ (m : ℕ) (_ : IsPowerful m)
      (_ : ¬ (4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1))), True :=
  ⟨8, isPowerful_eight, fun h => not_isPowerfulTriple_eight h.2.2.2.1, trivial⟩

theorem no_minimal_powerfulTriple_even_power_nonvacuous :
    ∃ (n z k : ℕ) (_ : ∀ n' < n, ¬ IsPowerfulTriple n') (_ : 2 ≤ k)
      (_ : n = z ^ (2 * k)), True :=
  ⟨16, 2, 2, fun n' hn' => no_powerfulTriple_le_million n' (by omega), le_refl 2, by decide,
    trivial⟩

theorem isPowerful_and_four_dvd_two_pow_mul_iff_nonvacuous :
    ∃ (_ : ℕ) (w : ℕ) (_ : IsPowerful w), True :=
  ⟨2, 1, isPowerful_one, trivial⟩

theorem no_four_pow_mul_sq_powerfulTriple_of_not_smaller_nonvacuous :
    ∃ (r w : ℕ) (_ : IsPowerful w) (_ : 2 ≤ r ∨ 2 ∣ w)
      (_ : ¬ (2 ^ r * w < 4 ^ r * w ^ 2 ∧ IsPowerfulTriple (2 ^ r * w) ∧
        IsPowerful (4 ^ r * w ^ 2 + 1))), True := by
  refine ⟨3, 1, isPowerful_one, Or.inl (by decide), ?_, trivial⟩
  intro h
  have h8 : 2 ^ 3 * 1 = 8 := by decide
  have ht8 : IsPowerfulTriple 8 := h8 ▸ h.2.1
  exact not_isPowerfulTriple_eight ht8

/-! ### Group C: Chebyshev–Jacobi, Cube-Middle `FLT(3)`, & 54-Digit `n = 2^a` LTE Cascade -/

theorem pell_chebyshev_invariance_nonvacuous :
    ∃ (d x y : ℤ) (_ : ℕ) (_ : x ^ 2 - d * y ^ 2 = 1), True :=
  ⟨7, 8, 3, 1, by norm_num, trivial⟩

theorem chebT_growth_lower_bound_nonvacuous :
    ∃ (x : ℤ) (_ : 2 ≤ x) (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨2, le_refl 2, 1, le_refl 1, trivial⟩

theorem chebyshev_jacobi_modulus_nonvacuous :
    ∃ (x : ℤ) (k p : ℕ) (_ : 4 ≤ x) (_ : (4 : ℤ) ∣ x) (_ : Odd k) (_ : 1 < k)
      (_ : Nat.Prime p) (_ : p ∣ k) (_ : p % 8 = 3 ∨ p % 8 = 5), True :=
  ⟨4, 3, 3, le_refl 4, dvd_refl 4, ⟨1, rfl⟩, by norm_num, Nat.prime_three, dvd_refl 3,
    Or.inl (by norm_num), trivial⟩

theorem chebyshev_jacobi_not_sq_or_two_sq_nonvacuous :
    ∃ (x : ℤ) (k p : ℕ) (_ : 4 ≤ x) (_ : (4 : ℤ) ∣ x) (_ : Odd k) (_ : 1 < k)
      (_ : Nat.Prime p) (_ : p ∣ k) (_ : p % 8 = 3 ∨ p % 8 = 5), True :=
  chebyshev_jacobi_modulus_nonvacuous

theorem no_cube_middle_div_three_nonvacuous :
    ∃ (x t_j : ℤ) (_ : 2 ≤ x) (_ : 4 ≤ t_j) (_ : (4 : ℤ) ∣ t_j) (_ : (3 : ℤ) ∣ t_j), True :=
  ⟨2, 12, le_refl 2, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, trivial⟩

theorem cube_middle_div3_impossible_nonvacuous :
    ∃ (x d_1 : ℤ) (j : ℕ) (_ : 2 ≤ x) (_ : 4 ≤ d_1) (_ : (4 : ℤ) ∣ d_1)
      (_ : Odd j) (_ : (3 : ℤ) ∣ chebT j d_1), True :=
  ⟨2, 12, 1, le_refl 2, by norm_num, ⟨3, by norm_num⟩, ⟨0, rfl⟩,
    ⟨4, by change (12 : ℤ) = 3 * 4; norm_num⟩, trivial⟩

theorem no_power_of_two_two_pow_exp_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem no_power_of_two_even_descent_nonvacuous :
    ∃ (_ : ℕ) (u : ℕ) (_ : Odd u) (_ : ¬ (3 ≤ u ∧ IsPowerfulTriple (2 ^ u))), True :=
  ⟨0, 1, ⟨0, rfl⟩, fun h => by have := h.1; omega, trivial⟩

theorem no_power_of_two_powerfulTriple_not_dvd_54_digit_nonvacuous :
    ∃ (a : ℕ) (_ : ¬ (236292118378493202900985395194819406113736590850368283 ∣ a)), True :=
  ⟨1, fun h => by have := Nat.le_of_dvd (by norm_num) h; omega, trivial⟩

theorem no_power_of_two_powerfulTriple_le_10_pow_7e52_nonvacuous :
    ∃ (a : ℕ)
      (_ : 2 ^ a ≤ 10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10))),
      True := by
  have h : ∀ e : ℕ, 2 ^ 0 ≤ 10 ^ e := fun e => by
    rw [pow_zero]
    exact Nat.one_le_pow e 10 (by norm_num)
  exact ⟨0, h (3 * (236292118378493202900985395194819406113736590850368283 / 10)), trivial⟩

/-! ### Group D: Pell Wing-1, `10^6` Sieve, ABC Cutoffs, & All-`k` Hensel Stabilization -/

theorem chebT_rank_amplification_nonvacuous :
    ∃ (k₀ m q : ℕ) (x : ℤ) (_ : Odd k₀) (_ : Odd m) (_ : Nat.Prime q)
      (_ : chebT k₀ x % (q : ℤ) = 0) (_ : chebT k₀ x % ((q : ℤ) ^ 2) ≠ 0)
      (_ : chebT (k₀ * m) x % ((q : ℤ) ^ 2) = 0), True :=
  ⟨1, 3, 3, 3, ⟨0, rfl⟩, ⟨1, rfl⟩, Nat.prime_three, by decide, by decide, by decide, trivial⟩

theorem pell_wing1_t1_sq_bounds_nonvacuous :
    ∃ (d u1 d' : ℕ) (t1 : ℤ) (_ : 1 ≤ d) (_ : 1 ≤ u1)
      (_ : d' = d / Nat.gcd d u1) (_ : t1 ^ 2 - (d : ℤ) * (u1 : ℤ) ^ 2 = 1), True :=
  ⟨7, 3, 7, 8, by norm_num, by norm_num, by decide, by norm_num, trivial⟩

theorem wing1_analytic_gt_250000_nonvacuous :
    ∃ (d d' : ℕ) (T_1 : ℤ) (_ : 250000 < d) (_ : 3 ≤ d') (_ : d' ≤ d)
      (_ : Odd d') (_ : 1 ≤ T_1) (_ : (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * T_1 ^ 2), True :=
  ⟨250001, 3, 250001 ^ 2, by norm_num, le_refl 3, by norm_num, ⟨1, rfl⟩, by norm_num, by norm_num,
    trivial⟩

theorem no_powerfulTriple_le_million_nonvacuous :
    ∃ (n : ℕ) (_ : n ≤ 10 ^ 6), True :=
  ⟨0, by norm_num, trivial⟩

theorem no_fourth_power_powerfulTriple_le_trillion_nonvacuous :
    ∃ (z : ℕ) (_ : z ^ 4 ≤ 10 ^ 12), True :=
  ⟨0, by norm_num, trivial⟩

theorem no_powerfulTriple_violating_abc_global_slack_nonvacuous :
    ∃ (n : ℕ) (_ : n ^ 6 ≤ 196 * rad (n * (n ^ 2 - 1)) ^ 4), True := by
  refine ⟨2, ?_, trivial⟩
  have h6 : 2 * (2 ^ 2 - 1) = 6 := by decide
  rw [h6, rad_six]
  norm_num

theorem even_sq_sub_one_ne_cube_nonvacuous :
    ∃ (n : ℕ) (_ : ℕ) (_ : 2 ≤ n) (_ : Even n), True :=
  ⟨2, 1, le_refl 2, ⟨1, rfl⟩, trivial⟩

theorem radPrimeToD_cubed_le_sq_of_isPowerful_nonvacuous :
    ∃ (m : ℕ) (_ : ℕ) (_ : IsPowerful m), True :=
  ⟨1, 1, isPowerful_one, trivial⟩

theorem no_powerfulTriple_violating_abc_restricted_reyssat_nonvacuous :
    ∃ (n d m : ℕ) (_ : 1 ≤ d) (_ : Squarefree d) (_ : 1 ≤ m)
      (_ : n ^ 2 - 1 = d ^ 3 * m ^ 2) (_ : radPrimeToD m d ^ 3 ≤ m ^ 2)
      (_ : n ^ 14 ≤ rad (n * (n ^ 2 - 1)) ^ 12), True := by
  refine ⟨3, 2, 1, by decide, Nat.prime_two.squarefree, le_refl 1, by decide,
    by rw [radPrimeToD_one_two]; decide, ?_, trivial⟩
  have h24 : 3 * (3 ^ 2 - 1) = 3 * 2 ^ 3 := by decide
  have hrad : rad (3 * (3 ^ 2 - 1)) = 6 := by
    rw [h24, rad_mul_of_coprime (by decide) (by decide) (by decide),
      rad_pow (by decide), rad_of_squarefree Nat.prime_three.squarefree,
      rad_of_squarefree Nat.prime_two.squarefree]
  rw [hrad]
  norm_num

theorem no_mth_power_powerfulTriple_violating_abc_cutoff_nonvacuous :
    ∃ (z m : ℕ) (_ : 1 ≤ m)
      (_ : (z ^ (2 * m)) ^ (m + 1) ≤ 7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m)), True := by
  refine ⟨2, 1, le_refl 1, ?_, trivial⟩
  have h6 : 2 ^ 1 * (2 ^ (2 * 1) - 1) = 6 := by decide
  rw [h6, rad_six]
  norm_num

theorem no_fifth_power_powerfulTriple_violating_reyssat_nonvacuous :
    ∃ (z m : ℕ) (_ : 5 ≤ m)
      (_ : (z ^ (2 * m)) ^ 3 ≤ rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5), True := by
  refine ⟨2, 5, le_refl 5, ?_, trivial⟩
  have hp11 : Nat.Prime 11 := (prime_of_checkOddPrime (q := 11) (blocks := 1) (by decide)).1
  have hp31 : Nat.Prime 31 := (prime_of_checkOddPrime (q := 31) (blocks := 1) (by decide)).1
  have hfac : 2 ^ 5 * (2 ^ (2 * 5) - 1) = 2 ^ 5 * (3 * (11 * 31)) := by decide
  have hrad : rad (2 ^ 5 * (2 ^ (2 * 5) - 1)) = 2046 := by
    rw [hfac,
      rad_mul_of_coprime (by decide) (by decide) (by decide),
      rad_pow (by decide),
      rad_mul_of_coprime (by decide) (by decide) (by decide),
      rad_mul_of_coprime (by decide) (by decide) (by decide),
      rad_of_squarefree Nat.prime_two.squarefree,
      rad_of_squarefree Nat.prime_three.squarefree,
      rad_of_squarefree hp11.squarefree,
      rad_of_squarefree hp31.squarefree]
  rw [hrad]
  norm_num

theorem mem_localAdmissible_iff_exists_lift_nonvacuous :
    ∃ (p k : ℕ) (_ : Nat.Prime p) (_ : 2 ≤ k) (_ : ZMod (p ^ k)), True :=
  ⟨2, 2, Nat.prime_two, le_refl 2, 0, trivial⟩

theorem hensel_stabilization_all_k_nonvacuous :
    ∃ (p k : ℕ) (_ : 2 ≤ p) (_ : 2 ≤ k), True :=
  ⟨2, 2, le_refl 2, le_refl 2, trivial⟩

theorem hensel_local_count_two_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_refl 2, trivial⟩

theorem hensel_local_count_odd_prime_nonvacuous :
    ∃ (p k : ℕ) (_ : Nat.Prime p) (_ : 3 ≤ p) (_ : 2 ≤ k), True :=
  ⟨3, 2, Nat.prime_three, le_refl 3, le_refl 2, trivial⟩

end ErdosMollinWalsh.Sanity

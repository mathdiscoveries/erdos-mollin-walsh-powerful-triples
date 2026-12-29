/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Palomar Challenge: Erdős–Mollin–Walsh Conjecture (#364)

Self-contained problem specification for all 56 compared theorems (32 main and 24 supporting) of `ErdosMollinWalsh`:
- Sharp polynomial Wronskian barriers, `(4, 3)` saturation, `D ∈ {1, 2, 3, 5}` exclusions,
  and `k ≤ 3` AP bounds over algebraically closed fields of characteristic zero, with integer polynomials tested after complexification.
- Canonical `a ^ 2 * b ^ 3` representation, 2-adic / mod-8 outer-kernel split, adjacent square
  and Catalan-conditional adjacent pure-power exclusions, and squared-powerful / `4 ^ r * w ^ 2`
  iterated descents with `r = 1` boundary guard;
- Chebyshev–Jacobi obstruction for `p ≡ 3, 5 (mod 8)`, cube-middle `FLT(3)` elimination, and the
  54-digit power-of-two LTE bound `n = 2 ^ a > 10 ^ (7.08 × 10 ^ 52)`;
- Multi-witness Chebyshev rank amplification, Pell Wing-1 bounds and concrete refutations, the
  in-kernel two-wing `10 ^ 6` scan (`z ^ 4 > 10 ^ 12`), integer-power ABC cutoffs vs. Reyssat,
  and all-`k ≥ 2` Hensel stabilization with CRT sieve densities through `P = 997`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace ErdosMollinWalsh

open Polynomial

/-! ## Core Problem Definitions -/

/-- A polynomial `F : K[X]` is powerful if `F ≠ 0` and every root of `F` in `K` has
multiplicity at least `2`. -/
def IsPowerfulPoly {K : Type*} [CommRing K] (F : K[X]) : Prop :=
  F ≠ 0 ∧ ∀ r : K, F.eval r = 0 → 2 ≤ F.rootMultiplicity r

/-- Extremal degree-4 middle polynomial `P_4_3 = (X ^ 2 + 1) ^ 2` in `ℤ[X]`. -/
noncomputable def P_4_3 : ℤ[X] := (X ^ 2 + 1) ^ 2

/-- Extremal degree-3 common difference `4 * X * (X ^ 2 - 1)` in `ℤ[X]` (ASCII identifier). -/
noncomputable def Delta_4_3 : ℤ[X] := 4 * X * (X ^ 2 - 1)

/-- A positive integer `m ≥ 1` is powerful (2-full / squarefull) if `p ^ 2 ∣ m` for every prime
`p ∣ m`. -/
def IsPowerful (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

/-- `n` is the middle of a consecutive powerful triple `(n - 1, n, n + 1)` (`n ≥ 2`). -/
def IsPowerfulTriple (n : ℕ) : Prop :=
  2 ≤ n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)

/-- `m` is a pure power `x ^ p` with `x ≥ 2` and `p ≥ 2`. -/
def IsPurePower (m : ℕ) : Prop :=
  ∃ x p : ℕ, 2 ≤ x ∧ 2 ≤ p ∧ m = x ^ p

/-- Catalan–Mihăilescu. For `x, y, p, q ≥ 2`, `x ^ p + 1 = y ^ q` has only `2 ^ 3 + 1 = 3 ^ 2`. -/
def CatalanHypothesis : Prop :=
  ∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ p → 2 ≤ q → x ^ p + 1 = y ^ q →
    x = 2 ∧ p = 3 ∧ y = 3 ∧ q = 2

/-- Computable first-kind Chebyshev evaluation `T_k(x)` on `ℤ` (`T_0 = 1`, `T_1 = x`). -/
def chebT : ℕ → ℤ → ℤ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => 2 * x * chebT (k + 1) x - chebT k x

/-- Computable Pell-indexed second-kind Chebyshev evaluation `U_k(x)` on `ℤ` (`U_0 = 0`, `U_1 = 1`). -/
def chebU : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, x => 2 * x * chebU (k + 1) x - chebU k x

/-- For positive `m`, `rad m = ∏_{p ∣ m} p` over primes. The empty product gives `rad 0 = 1`. -/
def rad (m : ℕ) : ℕ := m.primeFactors.prod id

/-- For positive `m`, `rad'(m) = ∏_{p ∣ m, p ∤ d} p` over primes, with `radPrimeToD 0 d = 1`. -/
def radPrimeToD (m d : ℕ) : ℕ :=
  (m.primeFactors.filter fun p => ¬ p ∣ d).prod id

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

/-- Exact rational local factor `(p^2 - 3p + 3) / p^2` for odd primes `p ≥ 3`. -/
def oddLocalDensity (p : ℕ) : ℚ :=
  ((p ^ 2 - 3 * p + 3 : ℕ) : ℚ) / ((p : ℚ) ^ 2)

/-! ## Group A: Polynomial Wronskian Barrier & `(4, 3)` Saturation -/

/-- Over an algebraically closed field `K`, `IsPowerfulPoly F` holds iff `F ≠ 0` and every
irreducible polynomial `q : K[X]` dividing `F` satisfies `q ^ 2 ∣ F`. -/
theorem isPowerfulPoly_iff_forall_irreducible_sq_dvd {K : Type*} [Field K] [IsAlgClosed K]
    (F : K[X]) :
    IsPowerfulPoly F ↔ F ≠ 0 ∧ ∀ q : K[X], Irreducible q → q ∣ F → q ^ 2 ∣ F := by
  sorry

/-- Characteristic-0 base change: for a field `K` of characteristic `0` and an algebraically closed
extension `L / K`, `F.map (algebraMap K L)` is `IsPowerfulPoly` iff `F ≠ 0` and every irreducible
factor `q : K[X]` of `F` satisfies `q ^ 2 ∣ F`. -/
theorem isPowerfulPoly_map_algebraMap_iff {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] [IsAlgClosed L] (F : K[X]) :
    IsPowerfulPoly (F.map (algebraMap K L)) ↔
      F ≠ 0 ∧ ∀ q : K[X], Irreducible q → q ∣ F → q ^ 2 ∣ F := by
  sorry

/-- Gauss-lemma characterization over `ℤ[X]`: `F.map (Int.castRingHom ℂ)` is `IsPowerfulPoly` iff
`F ≠ 0` and every primitive irreducible `q : ℤ[X]` dividing `F` satisfies `q ^ 2 ∣ F`. -/
theorem isPowerfulPoly_map_intCast_iff_primitive_sq_dvd (F : ℤ[X]) :
    IsPowerfulPoly (F.map (Int.castRingHom ℂ)) ↔
      F ≠ 0 ∧ ∀ q : ℤ[X], q.IsPrimitive → Irreducible q → q ∣ F → q ^ 2 ∣ F := by
  sorry

/-- Constant-shift impossibility (cf. Stothers 1981, Mason 1984): over an algebraically closed
field `K` of characteristic `0`, no non-constant polynomial `P : K[X]` has two distinct constants
`c₁ ≠ c₂` making both `P + C c₁` and `P + C c₂` powerful. -/
theorem no_two_powerful_constant_shifts {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hP : 1 ≤ P.natDegree) {c₁ c₂ : K} (hc : c₁ ≠ c₂) :
    ¬ (IsPowerfulPoly (P + C c₁) ∧ IsPowerfulPoly (P + C c₂)) := by
  sorry

/-- Over an algebraically closed field `K` of characteristic `0`, no non-constant polynomial `P`
makes `(P - 1, P, P + 1)` simultaneously powerful. -/
theorem no_powerful_consecutive_poly {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hP : 1 ≤ P.natDegree) :
    ¬ (IsPowerfulPoly (P - 1) ∧ IsPowerfulPoly P ∧ IsPowerfulPoly (P + 1)) := by
  sorry

/-- No non-constant integer polynomial `P : ℤ[X]` makes `(P - 1)` and `(P + 1)` simultaneously
powerful over `ℂ[X]`. -/
theorem no_powerful_consecutive_int_poly (P : ℤ[X]) (hP : 1 ≤ P.natDegree) :
    ¬ (IsPowerfulPoly ((P - 1).map (Int.castRingHom ℂ)) ∧
       IsPowerfulPoly ((P + 1).map (Int.castRingHom ℂ))) := by
  sorry

/-- No non-constant integer polynomial `P : ℤ[X]` makes `(P - 1, P, P + 1)` simultaneously
powerful over `ℂ[X]`. -/
theorem no_powerful_triple_int_poly (P : ℤ[X]) (hP : 1 ≤ P.natDegree) :
    ¬ (IsPowerfulPoly ((P - 1).map (Int.castRingHom ℂ)) ∧
       IsPowerfulPoly (P.map (Int.castRingHom ℂ)) ∧
       IsPowerfulPoly ((P + 1).map (Int.castRingHom ℂ))) := by
  sorry

/-- Over an algebraically closed field of characteristic zero, take coprime `P, Δ` with `Δ ≠ 0`
and `deg Δ < deg P`. Powerful `P - Δ, P, P + Δ` imply `3⌈deg P / 2⌉ ≤ deg P + deg Δ - 1`. -/
theorem wronskian_coprime_powerful_3ap_bound {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hm1 : IsPowerfulPoly (P - Δ)) (h0 : IsPowerfulPoly P) (hp1 : IsPowerfulPoly (P + Δ)) :
    3 * ((P.natDegree + 1) / 2) ≤ P.natDegree + Δ.natDegree - 1 := by
  sorry

/-- Over an algebraically closed field of characteristic zero, take coprime `P, Δ` with `Δ ≠ 0`
and `deg Δ < deg P`. If `P - Δ, P, P + Δ` are powerful, then `⌈D / 2⌉ + 1 ≤ deg Δ` for `D = deg P`. -/
theorem wronskian_coprime_powerful_3ap_deg_delta {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hm1 : IsPowerfulPoly (P - Δ)) (h0 : IsPowerfulPoly P) (hp1 : IsPowerfulPoly (P + Δ)) :
    (P.natDegree + 1) / 2 + 1 ≤ Δ.natDegree := by
  sorry

/-- Over an algebraically closed field of characteristic zero, take coprime `P, Δ` with `Δ ≠ 0`
and `deg Δ < deg P`. If `P - Δ, P, P + Δ` are powerful, then `⌈D / 2⌉ + 2 ≤ deg Δ` for odd `D = deg P`. -/
theorem wronskian_coprime_powerful_3ap_odd_deg_delta {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hodd : Odd P.natDegree)
    (hm1 : IsPowerfulPoly (P - Δ)) (h0 : IsPowerfulPoly P) (hp1 : IsPowerfulPoly (P + Δ)) :
    (P.natDegree + 1) / 2 + 2 ≤ Δ.natDegree := by
  sorry

/-- Over an algebraically closed field of characteristic zero, no coprime powerful 3-AP
`P - Δ, P, P + Δ` with `Δ ≠ 0` and `deg Δ < deg P` exists for `deg P ∈ {1, 2, 3, 5}`. -/
theorem no_coprime_powerful_3ap_deg_1_2_3_5 {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hdeg : P.natDegree = 1 ∨ P.natDegree = 2 ∨ P.natDegree = 3 ∨ P.natDegree = 5) :
    ¬ (IsPowerfulPoly (P - Δ) ∧ IsPowerfulPoly P ∧ IsPowerfulPoly (P + Δ)) := by
  sorry

/-- Over an algebraically closed field of characteristic zero, let `P, Δ` be coprime with `Δ ≠ 0`
and `deg Δ < deg P`. If `P + j * Δ` is powerful for every `0 ≤ j < k`, then `k ≤ 3`. -/
theorem wronskian_coprime_powerful_kap_le_three {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]} {k : ℕ}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hpow : ∀ j : ℕ, j < k → IsPowerfulPoly (P + C (j : K) * Δ)) :
    k ≤ 3 := by
  sorry

/-- Over an algebraically closed field of characteristic zero, no coprime powerful four-term AP
`P, P + Δ, P + 2Δ, P + 3Δ` exists with `Δ ≠ 0` and `deg Δ < deg P`. -/
theorem no_four_term_coprime_powerful_poly_ap {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree) :
    ¬ ∀ j : ℕ, j < 4 → IsPowerfulPoly (P + C (j : K) * Δ) := by
  sorry

/-- Exact Wronskian saturation identity for `(P_4_3, Delta_4_3)` in `ℤ[X]`. -/
theorem wronskian_P_4_3_Delta_4_3 :
    Delta_4_3 * P_4_3.derivative - Delta_4_3.derivative * P_4_3 =
      4 * (X ^ 2 + 1) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) := by
  sorry

/-- Complete certification of the `(4, 3)` extremal 3-AP over `ℂ[X]` using `(P_4_3, Delta_4_3)`. -/
theorem sharp_4_3_wronskian_witness_exact :
    let PC := P_4_3.map (Int.castRingHom ℂ)
    let DC := Delta_4_3.map (Int.castRingHom ℂ)
    PC.natDegree = 4 ∧
    DC.natDegree = 3 ∧
    DC.natDegree = (PC.natDegree + 1) / 2 + 1 ∧
    IsCoprime (PC - DC) PC ∧
    IsCoprime PC (PC + DC) ∧
    IsCoprime (PC - DC) (PC + DC) ∧
    IsPowerfulPoly (PC - DC) ∧
    IsPowerfulPoly PC ∧
    IsPowerfulPoly (PC + DC) := by
  sorry

/-! ## Group B: 2-Adic / Mod-8 Split & Squared-Powerful Descent -/

/-- Canonical representation: `IsPowerful m` iff `m = a ^ 2 * b ^ 3` for some `a, b ≥ 1` with
`Squarefree b`. -/
theorem isPowerful_iff_exists_sq_mul_cube_squarefree (m : ℕ) :
    IsPowerful m ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  sorry

/-- Uniqueness of the canonical `(a, b)` decomposition `m = a ^ 2 * b ^ 3` with `Squarefree b`. -/
theorem sq_mul_cube_squarefree_unique {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁) (hsq₁ : Squarefree b₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂) (hsq₂ : Squarefree b₂)
    (heq : a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  sorry

/-- No natural number `n` not divisible by `4` is the middle of a powerful triple. -/
theorem no_powerfulTriple_not_four_dvd {n : ℕ} (h : ¬ 4 ∣ n) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- Unconditional mod-8 outer-kernel split for any `n ≥ 4` with `4 ∣ n` and canonical outer
decompositions `n - 1 = a_m ^ 2 * b_m ^ 3` and `n + 1 = a_p ^ 2 * b_p ^ 3`. -/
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
  sorry

/-- No natural number `n` whose predecessor `n - 1` is an even power `y ^ (2 * r)` of a natural
number `y` (`r ≥ 1`) is the middle of a powerful triple. -/
theorem no_even_power_pred_powerfulTriple {n y r : ℕ} (hr : 1 ≤ r) (heq : n - 1 = y ^ (2 * r)) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- No natural number `n` where either `(n - 1, n)` or `(n, n + 1)` are both squares is the middle
of a powerful triple. -/
theorem no_adjacent_squares_powerfulTriple {n x y : ℕ}
    (hadj : (n - 1 = x ^ 2 ∧ n = y ^ 2) ∨ (n = x ^ 2 ∧ n + 1 = y ^ 2)) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- Assuming `CatalanHypothesis` (Mihăilescu 2004), no natural number `n` where either
`(n - 1, n)` or `(n, n + 1)` are both pure powers is the middle of a powerful triple. -/
theorem no_adjacent_pure_powers_of_catalan_elim (hcat : CatalanHypothesis) {n : ℕ}
    (hadj : (IsPurePower (n - 1) ∧ IsPurePower n) ∨ (IsPurePower n ∧ IsPurePower (n + 1))) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- Squared-powerful descent: if `m` is powerful and does not already satisfy
`4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1)`, then `m ^ 2` is not the
middle of a powerful triple. -/
theorem no_squared_powerfulTriple_of_not_smaller {m : ℕ} (hm : IsPowerful m)
    (hno : ¬ (4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1))) :
    ¬ IsPowerfulTriple (m ^ 2) := by
  sorry

/-- Descent excludes `z ^ (2 * k)` (`k ≥ 2`) as a least powerful triple center. This complements
Sayim (2026), Theorem I.5.4, on the Pell index of square-type middles at any center. -/
theorem no_minimal_powerfulTriple_even_power {n z k : ℕ}
    (hmin : ∀ n' < n, ¬ IsPowerfulTriple n') (hk : 2 ≤ k) (heq : n = z ^ (2 * k)) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- Exact necessary and sufficient condition for `m = 2 ^ r * w` (`w` powerful) to satisfy both
`IsPowerful m` and `4 ∣ m`: `2 ≤ r ∨ 2 ∣ w`. -/
theorem isPowerful_and_four_dvd_two_pow_mul_iff {r w : ℕ} (hw : IsPowerful w) :
    (IsPowerful (2 ^ r * w) ∧ 4 ∣ 2 ^ r * w) ↔ 2 ≤ r ∨ 2 ∣ w := by
  sorry

/-- Exact `4 ^ r * w ^ 2` squared-powerful descent: when `w` is powerful and `2 ≤ r ∨ 2 ∣ w`, if
`2 ^ r * w` is not already a strictly smaller powerful triple with `IsPowerful (4 ^ r * w ^ 2 + 1)`,
then `4 ^ r * w ^ 2` is not the middle of a powerful triple. -/
theorem no_four_pow_mul_sq_powerfulTriple_of_not_smaller {r w : ℕ} (hw : IsPowerful w)
    (hcond : 2 ≤ r ∨ 2 ∣ w)
    (hno : ¬ (2 ^ r * w < 4 ^ r * w ^ 2 ∧ IsPowerfulTriple (2 ^ r * w) ∧
      IsPowerful (4 ^ r * w ^ 2 + 1))) :
    ¬ IsPowerfulTriple (4 ^ r * w ^ 2) := by
  sorry

/-- Sharp boundary guard at `r = 1` with odd powerful `w ∈ {9, 49}`: `w` is powerful while
`2 ^ 1 * w` is not powerful. -/
theorem r1_odd_w_counterexample :
    IsPowerful 9 ∧ ¬ IsPowerful (2 ^ 1 * 9) ∧
      IsPowerful 49 ∧ ¬ IsPowerful (2 ^ 1 * 49) := by
  sorry

/-! ## Group C: Chebyshev–Jacobi, Cube-Middle `FLT(3)`, & 54-Digit `n = 2^a` LTE Cascade -/

/-- Pell invariance: if `x ^ 2 - d * y ^ 2 = 1`, then
`(chebT k x) ^ 2 - d * (y * chebU k x) ^ 2 = 1` for every `k : ℕ`. -/
theorem pell_chebyshev_invariance {d x y : ℤ} (k : ℕ) (hpell : x ^ 2 - d * y ^ 2 = 1) :
    (chebT k x) ^ 2 - d * (y * chebU k x) ^ 2 = 1 := by
  sorry

/-- Zero-float Chebyshev growth lower bound: for all `x ≥ 2` and `k ≥ 1`,
`x * (2 * x - 1) ^ (k - 1) ≤ chebT k x`. -/
theorem chebT_growth_lower_bound {x : ℤ} (hx : 2 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x * (2 * x - 1) ^ (k - 1) ≤ chebT k x := by
  sorry

/-- Chebyshev–Jacobi modulus construction for `p ≡ 3, 5 (mod 8)` (cf. Ljunggren 1942, Cohn 1997,
Bennett–Walsh 1999): produces an odd modulus `M > 1`, `M % 8 = 7`, dividing
`chebT k x + chebT (k / p) x`, with `jacobiSym (chebT k x) M = -1` and
`jacobiSym (2 * chebT k x) M = -1`. -/
theorem chebyshev_jacobi_modulus {x : ℤ} {k p : ℕ}
    (hx4 : 4 ≤ x) (h4x : (4 : ℤ) ∣ x) (hk_odd : Odd k) (_hk1 : 1 < k)
    (_hp : Nat.Prime p) (hp_dvd : p ∣ k) (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    ∃ M : ℕ, Odd M ∧ 1 < M ∧ M % 8 = 7 ∧
      ((M : ℤ) ∣ chebT k x + chebT (k / p) x) ∧
      jacobiSym (chebT k x) M = -1 ∧
      jacobiSym (2 * chebT k x) M = -1 := by
  sorry

/-- For `x ≥ 4` divisible by 4 and odd `k > 1` having a prime divisor `p ≡ 3, 5 (mod 8)`,
the Chebyshev–Jacobi obstruction rules out both `chebT k x = X ^ 2` and `chebT k x = 2 * Z ^ 2`. -/
theorem chebyshev_jacobi_not_sq_or_two_sq {x : ℤ} {k p : ℕ}
    (hx4 : 4 ≤ x) (h4x : (4 : ℤ) ∣ x) (hk_odd : Odd k) (hk1 : 1 < k)
    (hp : Nat.Prime p) (hp_dvd : p ∣ k) (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    (∀ X : ℤ, chebT k x ≠ X ^ 2) ∧ (∀ Z : ℤ, chebT k x ≠ 2 * Z ^ 2) := by
  sorry

/-- Cube-middle elimination via `fermatLastTheoremThree`: no `x ≥ 2`, `t_j ≥ 4` with `4 ∣ t_j` and
`3 ∣ t_j` satisfy `x ^ 3 = t_j * (4 * t_j ^ 2 - 3)`. -/
theorem no_cube_middle_div_three {x t_j : ℤ}
    (hx : 2 ≤ x) (htj : 4 ≤ t_j) (h4 : (4 : ℤ) ∣ t_j) (h3 : (3 : ℤ) ∣ t_j) :
    x ^ 3 ≠ t_j * (4 * t_j ^ 2 - 3) := by
  sorry

/-- Pell-Chebyshev cube-middle elimination: for `x ≥ 2`, `d_1 ≥ 4` (`4 ∣ d_1`), odd `j`, and
`3 ∣ chebT j d_1`, one has `x ^ 3 ≠ chebT (3 * j) d_1`. -/
theorem cube_middle_div3_impossible {x d_1 : ℤ} {j : ℕ}
    (hx : 2 ≤ x) (hd1 : 4 ≤ d_1) (h4 : (4 : ℤ) ∣ d_1)
    (hj_odd : Odd j) (h3 : (3 : ℤ) ∣ chebT j d_1) :
    x ^ 3 ≠ chebT (3 * j) d_1 := by
  sorry

/-- No integer of the form `2 ^ (2 ^ s)` is the middle of a powerful triple. -/
theorem no_power_of_two_two_pow_exp (s : ℕ) :
    ¬ IsPowerfulTriple (2 ^ (2 ^ s)) := by
  sorry

/-- Even-exponent descent for `2 ^ a`: for any `s` and odd `u`, if `¬ (3 ≤ u ∧ IsPowerfulTriple (2 ^ u))`,
then `2 ^ (2 ^ s * u)` is not the middle of a powerful triple. -/
theorem no_power_of_two_even_descent {s u : ℕ} (hu_odd : Odd u)
    (hno : ¬ (3 ≤ u ∧ IsPowerfulTriple (2 ^ u))) :
    ¬ IsPowerfulTriple (2 ^ (2 ^ s * u)) := by
  sorry

/-- Deterministic 17-prime LTE forced divisor for `n = 2 ^ a`: no `2 ^ a` whose exponent `a` is not
divisible by `236292118378493202900985395194819406113736590850368283` is the middle of a powerful
triple. -/
theorem no_power_of_two_powerfulTriple_not_dvd_54_digit {a : ℕ}
    (hndvd : ¬ (236292118378493202900985395194819406113736590850368283 ∣ a)) :
    ¬ IsPowerfulTriple (2 ^ a) := by
  sorry

/-- Unconditional 54-digit exponent lower bound for `n = 2 ^ a` (improving Sayim 2026 by 48 orders
of magnitude): no `2 ^ a ≤ 10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10))`
is the middle of a powerful triple. -/
theorem no_power_of_two_powerfulTriple_le_10_pow_7e52 {a : ℕ}
    (hle : 2 ^ a ≤ 10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10))) :
    ¬ IsPowerfulTriple (2 ^ a) := by
  sorry

/-! ## Group D: Pell Wing-1, `10^6` Sieve, ABC Cutoffs, & All-`k` Hensel Stabilization -/

/-- Multi-witness Chebyshev rank amplification: for odd `k₀`, odd `m`, and prime `q`,
`v_q(chebT k₀ x) = 1` and `q ^ 2 ∣ chebT (k₀ * m) x` force `(q : ℤ) ∣ (m : ℤ)`. -/
theorem chebT_rank_amplification {k₀ m q : ℕ} (x : ℤ)
    (_hk₀ : Odd k₀) (hm : Odd m) (hq : Nat.Prime q)
    (hdiv1 : chebT k₀ x % (q : ℤ) = 0)
    (hndiv2 : chebT k₀ x % ((q : ℤ) ^ 2) ≠ 0)
    (hm_div2 : chebT (k₀ * m) x % ((q : ℤ) ^ 2) = 0) :
    (q : ℤ) ∣ (m : ℤ) := by
  sorry

/-- Pell Wing-1 `T_1` square bounds: `d' ≤ d`, `d < t1 ^ 2`, and `d ^ 3 < d' ^ 2 * t1 ^ 2`. -/
theorem pell_wing1_t1_sq_bounds {d u1 d' : ℕ} {t1 : ℤ}
    (hd : 1 ≤ d) (hu1 : 1 ≤ u1) (hd' : d' = d / Nat.gcd d u1)
    (hpell : t1 ^ 2 - (d : ℤ) * (u1 : ℤ) ^ 2 = 1) :
    d' ≤ d ∧ (d : ℤ) < t1 ^ 2 ∧ (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * t1 ^ 2 := by
  sorry

/-- Analytic Wing-1 bound for `d > 250,000`: `(10 : ℤ) ^ 23 < chebT d' T_1`. -/
theorem wing1_analytic_gt_250000 {d d' : ℕ} {T_1 : ℤ}
    (hd : 250000 < d) (hd'3 : 3 ≤ d') (hd'_le : d' ≤ d) (hd'_odd : Odd d')
    (hT1_pos : 1 ≤ T_1) (hbound : (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * T_1 ^ 2) :
    (10 : ℤ) ^ 23 < chebT d' T_1 := by
  sorry

/-- Concrete Wing-1 lattice refutation `(d, k) = (7, 7)`, `n = 130576328` (`v_29(n) = 1`). -/
theorem wing1_d7_k7_not_powerful :
    (8 : ℤ) ^ 2 - 7 * (3 : ℤ) ^ 2 = 1 ∧
      chebT 7 8 = 130576328 ∧
      29 ∣ 130576328 ∧ ¬ 29 ^ 2 ∣ 130576328 ∧
      ¬ IsPowerful 130576328 ∧ ¬ IsPowerfulTriple 130576328 := by
  sorry

/-- Concrete Wing-1 lattice refutation `(d, k) = (15, 15)`, `n = 13837575261124` (`v_19(n) = 1`). -/
theorem wing1_d15_k15_not_powerful :
    (4 : ℤ) ^ 2 - 15 * (1 : ℤ) ^ 2 = 1 ∧
      chebT 15 4 = 13837575261124 ∧
      19 ∣ 13837575261124 ∧ ¬ 19 ^ 2 ∣ 13837575261124 ∧
      ¬ IsPowerful 13837575261124 ∧ ¬ IsPowerfulTriple 13837575261124 := by
  sorry

/-- Concrete Wing-1 lattice refutation `(d, k) = (7, 21)`, `n = 8905398244301708746029224`
(`v_11(n) = 1`). -/
theorem wing1_d7_k21_not_powerful :
    chebT 21 8 = 8905398244301708746029224 ∧
      11 ∣ 8905398244301708746029224 ∧ ¬ 11 ^ 2 ∣ 8905398244301708746029224 ∧
      ¬ IsPowerful 8905398244301708746029224 ∧
      ¬ IsPowerfulTriple 8905398244301708746029224 := by
  sorry

/-- Unconditional in-kernel two-wing exclusion: no `n ≤ 10 ^ 6` is the middle of a powerful triple. -/
theorem no_powerfulTriple_le_million :
    ∀ n ≤ 10 ^ 6, ¬ IsPowerfulTriple n := by
  sorry

/-- Unconditional in-kernel fourth-power middle bound: no `z ^ 4 ≤ 10 ^ 12` is the middle of a
powerful triple. -/
theorem no_fourth_power_powerfulTriple_le_trillion {z : ℕ} (hle : z ^ 4 ≤ 10 ^ 12) :
    ¬ IsPowerfulTriple (z ^ 4) := by
  sorry

/-- Global radical slack ABC cutoff: no `n` with `n ^ 6 ≤ 196 * rad (n * (n ^ 2 - 1)) ^ 4` is the
middle of a powerful triple. -/
theorem no_powerfulTriple_violating_abc_global_slack {n : ℕ}
    (hle : n ^ 6 ≤ 196 * rad (n * (n ^ 2 - 1)) ^ 4) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- Unconditional elimination of unit Pell cofactor `n ^ 2 - 1 = d ^ 3` for all even `n ≥ 2`. -/
theorem even_sq_sub_one_ne_cube {n d : ℕ} (hn2 : 2 ≤ n) (heven : Even n) :
    n ^ 2 - 1 ≠ d ^ 3 := by
  sorry

/-- Non-vacuity of the restricted cofactor regime: every `IsPowerful m` satisfies
`radPrimeToD m d ^ 3 ≤ rad m ^ 3 ∧ rad m ^ 3 ≤ m ^ 2`. -/
theorem radPrimeToD_cubed_le_sq_of_isPowerful {m d : ℕ} (hm : IsPowerful m) :
    radPrimeToD m d ^ 3 ≤ rad m ^ 3 ∧ rad m ^ 3 ≤ m ^ 2 := by
  sorry

/-- Restricted-radical cofactor ABC cutoff (`q > 12 / 7`): under `n ^ 2 - 1 = d ^ 3 * m ^ 2`
(`Squarefree d`, `radPrimeToD m d ^ 3 ≤ m ^ 2`), no `n` with `n ^ 14 ≤ rad (n * (n ^ 2 - 1)) ^ 12`
is the middle of a powerful triple. -/
theorem no_powerfulTriple_violating_abc_restricted_reyssat {n d m : ℕ}
    (hd1 : 1 ≤ d) (hsq_d : Squarefree d) (hm1 : 1 ≤ m)
    (hn2_eq : n ^ 2 - 1 = d ^ 3 * m ^ 2)
    (hrest : radPrimeToD m d ^ 3 ≤ m ^ 2)
    (hle : n ^ 14 ≤ rad (n * (n ^ 2 - 1)) ^ 12) :
    ¬ IsPowerfulTriple n := by
  sorry

/-- Both-wing `m`-th power middle ABC cutoff (`1 ≤ m`): no `z ^ m` with
`(z ^ (2 * m)) ^ (m + 1) ≤ 7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m)` is the middle of a
powerful triple. -/
theorem no_mth_power_powerfulTriple_violating_abc_cutoff {z m : ℕ} (hm1 : 1 ≤ m)
    (hle : (z ^ (2 * m)) ^ (m + 1) ≤ 7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m)) :
    ¬ IsPowerfulTriple (z ^ m) := by
  sorry

/-- Both-wing `m ≥ 5` middle ABC cutoff (`q > 5 / 3 > q_Reyssat`): no `z ^ m` (`5 ≤ m`) with
`(z ^ (2 * m)) ^ 3 ≤ rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5` is the middle of a powerful triple. -/
theorem no_fifth_power_powerfulTriple_violating_reyssat {z m : ℕ} (hm5 : 5 ≤ m)
    (hle : (z ^ (2 * m)) ^ 3 ≤ rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5) :
    ¬ IsPowerfulTriple (z ^ m) := by
  sorry

/-- Positive-lift equivalence: for prime `p`, `2 ≤ k`, and `r : ZMod (p ^ k)`,
`r ∈ localAdmissible p k` iff `r` lifts to `N ≥ 1` avoiding `v_p = 1` on `(N - 1, N, N + 1)`. -/
theorem mem_localAdmissible_iff_exists_lift {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k)
    (r : ZMod (p ^ k)) :
    r ∈ localAdmissible p k ↔
      ∃ N : ℕ, 1 ≤ N ∧ (N : ZMod (p ^ k)) = r ∧
        ¬ (p ∣ N - 1 ∧ ¬ p ^ 2 ∣ N - 1) ∧
        ¬ (p ∣ N ∧ ¬ p ^ 2 ∣ N) ∧
        ¬ (p ∣ N + 1 ∧ ¬ p ^ 2 ∣ N + 1) := by
  sorry

/-- Universal Hensel stabilization at `p ^ 2`: for all `p ≥ 2` and `k ≥ 2`,
`(localAdmissible p k).card = (localAdmissible p 2).card * p ^ (k - 2)`. -/
theorem hensel_stabilization_all_k {p k : ℕ} (hp2 : 2 ≤ p) (hk : 2 ≤ k) :
    (localAdmissible p k).card = (localAdmissible p 2).card * p ^ (k - 2) := by
  sorry

/-- Complete `p = 2` Hensel law for all `k ≥ 2`: `(localAdmissible 2 k).card = 2 ^ (k - 2)` and
`4 * (localAdmissible 2 k).card = 2 ^ k`. -/
theorem hensel_local_count_two {k : ℕ} (hk : 2 ≤ k) :
    (localAdmissible 2 k).card = 2 ^ (k - 2) ∧
      4 * (localAdmissible 2 k).card = 2 ^ k := by
  sorry

/-- Complete odd-prime Hensel stabilization for every odd prime `p ≥ 3` and every `k ≥ 2`:
`(localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ (k - 2)` with `3 ≤ p ^ 2 - 3 * p + 3`. -/
theorem hensel_local_count_odd_prime {p k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hk : 2 ≤ k) :
    (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ (k - 2) ∧
      3 ≤ p ^ 2 - 3 * p + 3 ∧
      p ^ 2 * (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ k := by
  sorry

/-- Pure-`Finset` CRT sieve density at `P = 997`:
`δ(997) = (1 / 4) * ∏_{3 ≤ p ≤ 997, p prime} oddLocalDensity p` satisfies `0 < δ(997)`,
`818 * δ(997) ≤ 1`, `1 < 819 * δ(997)` (`⌊1 / δ(997)⌋ = 818`), and `800 * δ(997) < 1`. -/
theorem sieve_density_997_finset :
    let δ : ℚ := (1 / 4 : ℚ) *
      ((Finset.range 998).filter fun p => 3 ≤ p ∧ Nat.Prime p).prod oddLocalDensity
    0 < δ ∧ 818 * δ ≤ 1 ∧ 1 < 819 * δ ∧ 800 * δ < 1 := by
  sorry

end ErdosMollinWalsh

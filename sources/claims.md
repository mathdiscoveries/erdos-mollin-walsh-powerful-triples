# Canonical Claim Ledger — `erdos-mollin-walsh-powerful-triples` (`ErdosMollinWalsh`)

Source document for statement-fidelity verification of `lean/Challenge.lean` and `lean/ErdosMollinWalsh/`.
Companion record: *Structural exclusions, polynomial Wronskian barriers, and power-of-two bounds for the Erdős–Mollin–Walsh conjecture*, `https://mathdiscoveries.org/results/erdos-mollin-walsh-powerful-triples`.

The Erdős–Mollin–Walsh Conjecture (Erdős Problem `#364`) asserts that there is no natural `n ≥ 2` for which `n - 1`, `n`, and `n + 1` are all powerful (where a powerful number is a positive integer `m ≥ 1` such that `p ^ 2` divides `m` for every prime `p` dividing `m`). Every compared theorem (`C01`–`C58`, in exact `Challenge.lean` and `comparator.json` order) is stated below with exact checked quantifiers, domains, numeric constants, hypotheses, and conjuncts matching `Challenge.lean`. All 58 compared theorems (`32` main and `26` supporting) are formalized in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero `sorry` in the proof implementation excluding the 58 specification placeholders in `Challenge.lean`, zero `admit`, zero `native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only): 57 theorems are proved completely unconditionally, and 1 theorem (`C22`, `ErdosMollinWalsh.no_adjacent_pure_powers_of_catalan_elim`) is parameterized explicitly by the sole cited external literature hypothesis `ErdosMollinWalsh.CatalanHypothesis` (Mihăilescu 2004, never axiomatized).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Coverage Summary & Frozen-File Errata

- **Main compared theorems (`32` of `58`):** `C04`, `C07`–`C12`, `C15` (Group A: polynomial constant-shift impossibility, sharp Wronskian 3-AP bounds — general bound attained at `(4, 3)` and odd-degree refinement attained at `(7, 6)` in `Sanity.lean` — degree `{1, 2, 3, 5}` exclusions, `k ≤ 3` AP length bound, and `(4, 3)` saturation witness); `C19`–`C24`, `C26` (Group B: mod-8 outer-kernel split, predecessor even-power exclusion, unconditional adjacent-squares exclusion, Catalan-conditional adjacent pure-powers exclusion, squared-powerful descent, unconditional least-center exclusion `n ≠ z^(2k)` for `k ≥ 2`, and `4^r * w^2` descent for powerful `w` with `r ≥ 2 ∨ 2 ∣ w`); `C30`–`C31`, `C33`, `C36`–`C37` (Group C: Chebyshev–Jacobi modulus and square/twice-square obstruction, Pell–Chebyshev cube-middle `FLT(3)` elimination, 17-prime 54-digit forced LTE divisor `L ∣ a` forcing `a ≥ L`, and hypothetical power-of-two triple-center lower bound `2^a > 10^(7.08 × 10^52)`); `C38`, `C40`, `C44`–`C47`, `C49`–`C51`, `C54`, `C56`, `C58` (Group D: Chebyshev rank amplification, analytic Wing-1 bound `T_{d'}(T_1) > 10^23` for admissible parameters with `d > 250,000`, in-kernel exclusions of natural centers `n ≤ 10^6` and fourth-power centers `z^4 ≤ 10^{12}`, global radical-slack ABC cutoff, `n^2 - 1 ≠ d^3` elimination, restricted-radical `q > 12/7` exclusion (`C49`), `m`-th power exclusion with factor `7^m` (`C50`, `m ≥ 1`), `m ≥ 5` `q > 5/3` exclusion (`C51`), Hensel stabilization for every `k ≥ 2`, odd-prime Hensel count for `k ≥ 2`, and pure-`Finset` CRT local density product through prime `P = 997`).
- **Supporting compared theorems (`26` of `58`):** `C01`–`C03`, `C05`–`C06`, `C13`–`C14`, `C16`–`C18`, `C25`, `C27`–`C29`, `C32`, `C34`–`C35`, `C39`, `C41`–`C43`, `C48`, `C52`–`C53`, `C55`, `C57`.
- **Total compared Lean 4 theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`):** `58 / 58` compared theorems, comprising `32` main and `26` supporting (mechanical comparator match `58 / 58` PASS), within a package of `9` `.lean` files (`6,421` lines), with `172` declarations separately axiom-checked via `#print axioms` in `Verify.lean`, `14` pure-term public definitions in `Challenge.lean`, and `84` public `Sanity.lean` theorems (`49` non-vacuity witnesses covering all `49` binder-bearing compared theorems with cited `CatalanHypothesis` stripped on `C22` + `35` definition tests covering `13` of `14` public definitions, alongside `9` zero-binder compared theorems).
- **Frozen `Challenge.lean` synopsis erratum:** The frozen module header comment in `Challenge.lean` writes `"all 58 compared main theorems"`; the canonical count is **58 compared theorems, comprising 32 main and 26 supporting**.
- **Frozen `Sanity.lean` definition-test erratum:** The frozen section heading in `Sanity.lean` writes `"100% of Challenge.lean Surface"`; the section contains **35 definition tests covering 13 of 14 public definitions**. `CatalanHypothesis` is audited as a cited external proposition with no direct definition test, and `IsPowerfulTriple` has a conditional unfolding equivalence at `8` (whose right-hand side `IsPowerful 7` is false) together with negative instances, supplying no positive triple instance.

## Section 0: Specification Definitions (`Challenge.lean`)

All 14 public specification definitions are pure-term, tactic-free declarations in `namespace ErdosMollinWalsh`:

- `IsPowerfulPoly {K : Type*} [CommRing K] (F : Polynomial K) : Prop := F ≠ 0 ∧ ∀ r : K, F.eval r = 0 → 2 ≤ F.rootMultiplicity r`.
- `P_4_3 : Polynomial ℤ := (Polynomial.X ^ 2 + 1) ^ 2` and `Delta_4_3 : Polynomial ℤ := 4 * Polynomial.X * (Polynomial.X ^ 2 - 1)`.
- `IsPowerful (m : ℕ) : Prop := 1 ≤ m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m`.
- `IsPowerfulTriple (n : ℕ) : Prop := 2 ≤ n ∧ IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)` (the guard `2 ≤ n` ensures `n - 1 ≥ 1` with no `ℕ` subtraction truncation).
- `IsPurePower (m : ℕ) : Prop := ∃ x p : ℕ, 2 ≤ x ∧ 2 ≤ p ∧ m = x ^ p`.
- `CatalanHypothesis : Prop := ∀ x y p q : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ p → 2 ≤ q → x ^ p + 1 = y ^ q → x = 2 ∧ p = 3 ∧ y = 3 ∧ q = 2` (citing Preda Mihăilescu, *J. Reine Angew. Math.* **572** (2004), 167–195, `doi:10.1515/crll.2004.048`).
- `chebT : ℕ → ℤ → ℤ` defined recursively by `chebT 0 _ = 1`, `chebT 1 x = x`, `chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x`; `chebU : ℕ → ℤ → ℤ` defined recursively by `chebU 0 _ = 0`, `chebU 1 _ = 1`, `chebU (k + 2) x = 2 * x * chebU (k + 1) x - chebU k x`.
- `rad (m : ℕ) : ℕ := m.primeFactors.prod id` (the squarefree kernel `∏_{p ∣ m} p` for `m ≥ 1`, with `rad 0 = 1`); `radPrimeToD (m d : ℕ) : ℕ := (m.primeFactors.filter fun p => ¬ p ∣ d).prod id`.
- `isLocalNonVpOne (p x : ℕ) : Bool := (x % p != 0) || (x % (p ^ 2) == 0)`.
- `localAdmissible (p k : ℕ) : Finset (ZMod (p ^ k))` equals `∅` if `p ^ k = 0`, and otherwise `{r : ZMod (p ^ k) | isLocalNonVpOne p (r - 1).val && isLocalNonVpOne p r.val && isLocalNonVpOne p (r + 1).val}`.
- `oddLocalDensity (p : ℕ) : ℚ := ((p ^ 2 - 3 * p + 3 : ℕ) : ℚ) / ((p : ℚ) ^ 2)` (a total function on `ℕ`, taking off-domain values `0`, `3`, and `3 / 4` at `p = 0, 1, 2`; the density theorems `C57`–`C58` evaluate `oddLocalDensity` only at odd primes `p ≥ 3`, where `p ^ 2 ≥ 3 * p` prevents `ℕ` subtraction underflow and `p ^ 2 > 0`).

---

## Section 1: Compared Lean 4 Theorem Claims (`C01`–`C58`)

### Group A: Polynomial Wronskian Barrier & `(4, 3)` Saturation (`C01`–`C15`)

- **C01 (`ErdosMollinWalsh.isPowerfulPoly_iff_forall_irreducible_sq_dvd` — supporting; algebraically closed characterization):**
  Over any algebraically closed field K, a polynomial F : Polynomial K satisfies IsPowerfulPoly F if and only if F ≠ 0 and every irreducible polynomial q : Polynomial K dividing F satisfies q ^ 2 ∣ F.

- **C02 (`ErdosMollinWalsh.isPowerfulPoly_map_algebraMap_iff` — supporting; characteristic-0 base change):**
  For any field K of characteristic 0, algebraically closed field L with an algebra structure Algebra K L, and polynomial F : Polynomial K, the mapped polynomial Polynomial.map (algebraMap K L) F satisfies IsPowerfulPoly if and only if F ≠ 0 and every irreducible polynomial q : Polynomial K dividing F satisfies q ^ 2 ∣ F.

- **C03 (`ErdosMollinWalsh.isPowerfulPoly_map_intCast_iff_primitive_sq_dvd` — supporting; Gauss-lemma integer-polynomial characterization):**
  For every integer polynomial F : Polynomial ℤ, the complexified polynomial Polynomial.map (Int.castRingHom ℂ) F satisfies IsPowerfulPoly if and only if F ≠ 0 and every primitive irreducible polynomial q : Polynomial ℤ dividing F satisfies q ^ 2 ∣ F.

- **C04 (`ErdosMollinWalsh.no_two_powerful_constant_shifts` — main; Theorem 1.1(1) constant-shift impossibility):**
  Over any algebraically closed field K of characteristic 0, for any polynomial P : Polynomial K with 1 ≤ P.natDegree and any distinct constants c₁ ≠ c₂ in K, it is impossible for both P + Polynomial.C c₁ and P + Polynomial.C c₂ to satisfy IsPowerfulPoly.

- **C05 (`ErdosMollinWalsh.no_powerful_consecutive_poly` — supporting; consecutive polynomial triple impossibility over `K[X]`):**
  Over any algebraically closed field K of characteristic 0, for any polynomial P : Polynomial K with 1 ≤ P.natDegree, it is impossible for P - 1, P, and P + 1 to simultaneously satisfy IsPowerfulPoly.

- **C06 (`ErdosMollinWalsh.no_powerful_consecutive_int_poly` — supporting; consecutive integer-polynomial pair impossibility):**
  For every integer polynomial P : Polynomial ℤ with 1 ≤ P.natDegree, it is impossible for both Polynomial.map (Int.castRingHom ℂ) (P - 1) and Polynomial.map (Int.castRingHom ℂ) (P + 1) to satisfy IsPowerfulPoly.

- **C07 (`ErdosMollinWalsh.no_powerful_triple_int_poly` — main; Theorem 1.1(1) integer-polynomial triple impossibility):**
  For every integer polynomial P : Polynomial ℤ with 1 ≤ P.natDegree, it is impossible for Polynomial.map (Int.castRingHom ℂ) (P - 1), Polynomial.map (Int.castRingHom ℂ) P, and Polynomial.map (Int.castRingHom ℂ) (P + 1) to simultaneously satisfy IsPowerfulPoly.

- **C08 (`ErdosMollinWalsh.wronskian_coprime_powerful_3ap_bound` — main; Theorem 1.1(2) Wronskian degree inequality):**
  Over any algebraically closed field K of characteristic 0, if polynomials P, Δ : Polynomial K satisfy IsCoprime P Δ, Δ ≠ 0, Δ.natDegree < P.natDegree, IsPowerfulPoly (P - Δ), IsPowerfulPoly P, and IsPowerfulPoly (P + Δ), then 3 * ((P.natDegree + 1) / 2) ≤ P.natDegree + Δ.natDegree - 1.

- **C09 (`ErdosMollinWalsh.wronskian_coprime_powerful_3ap_deg_delta` — main; Theorem 1.1(2) general lower bound on `deg Δ`):**
  Over any algebraically closed field K of characteristic 0, if polynomials P, Δ : Polynomial K satisfy IsCoprime P Δ, Δ ≠ 0, Δ.natDegree < P.natDegree, IsPowerfulPoly (P - Δ), IsPowerfulPoly P, and IsPowerfulPoly (P + Δ), then (P.natDegree + 1) / 2 + 1 ≤ Δ.natDegree.

- **C10 (`ErdosMollinWalsh.wronskian_coprime_powerful_3ap_odd_deg_delta` — main; Theorem 1.1(2) sharpened odd-degree bound on `deg Δ`):**
  Over any algebraically closed field K of characteristic 0, if polynomials P, Δ : Polynomial K satisfy IsCoprime P Δ, Δ ≠ 0, Δ.natDegree < P.natDegree, Odd P.natDegree, IsPowerfulPoly (P - Δ), IsPowerfulPoly P, and IsPowerfulPoly (P + Δ), then (P.natDegree + 1) / 2 + 2 ≤ Δ.natDegree.

- **C11 (`ErdosMollinWalsh.no_coprime_powerful_3ap_deg_1_2_3_5` — main; excluded small degrees `D ∈ {1, 2, 3, 5}`):**
  Over any algebraically closed field K of characteristic 0, if polynomials P, Δ : Polynomial K satisfy IsCoprime P Δ, Δ ≠ 0, Δ.natDegree < P.natDegree, and P.natDegree ∈ {1, 2, 3, 5}, then it is impossible for P - Δ, P, and P + Δ to simultaneously satisfy IsPowerfulPoly.

- **C12 (`ErdosMollinWalsh.wronskian_coprime_powerful_kap_le_three` — main; `k ≤ 3` AP length bound):**
  Over any algebraically closed field K of characteristic 0, if polynomials P, Δ : Polynomial K and a natural number k satisfy IsCoprime P Δ, Δ ≠ 0, Δ.natDegree < P.natDegree, and IsPowerfulPoly (P + Polynomial.C (j : K) * Δ) for every j < k, then k ≤ 3.

- **C13 (`ErdosMollinWalsh.no_four_term_coprime_powerful_poly_ap` — supporting; non-existence of 4-term coprime powerful polynomial APs):**
  Over any algebraically closed field K of characteristic 0, for any polynomials P, Δ : Polynomial K satisfying IsCoprime P Δ, Δ ≠ 0, and Δ.natDegree < P.natDegree, at least one of the four shifts P + Polynomial.C (j : K) * Δ (j < 4) fails to satisfy IsPowerfulPoly.

- **C14 (`ErdosMollinWalsh.wronskian_P_4_3_Delta_4_3` — supporting; exact `(4, 3)` Wronskian identity in `ℤ[X]`):**
  In Polynomial ℤ, Delta_4_3 * Polynomial.derivative P_4_3 - Polynomial.derivative Delta_4_3 * P_4_3 = 4 * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) * (Polynomial.X ^ 2 + 2 * Polynomial.X - 1).

- **C15 (`ErdosMollinWalsh.sharp_4_3_wronskian_witness_exact` — main; Theorem 1.1(2) sharp `(4, 3)` saturation witness for the general degree bound):**
  Setting PC := Polynomial.map (Int.castRingHom ℂ) P_4_3 and DC := Polynomial.map (Int.castRingHom ℂ) Delta_4_3, we have PC.natDegree = 4, DC.natDegree = 3, DC.natDegree = (PC.natDegree + 1) / 2 + 1, IsCoprime (PC - DC) PC, IsCoprime PC (PC + DC), IsCoprime (PC - DC) (PC + DC), IsPowerfulPoly (PC - DC), IsPowerfulPoly PC, and IsPowerfulPoly (PC + DC).

### Group B: 2-Adic / Mod-8 Split & Squared-Powerful Descent (`C16`–`C27`)

- **C16 (`ErdosMollinWalsh.isPowerful_iff_exists_sq_mul_cube_squarefree` — supporting; canonical `a^2 * b^3` representation):**
  For every natural number m, IsPowerful m holds if and only if there exist natural numbers a and b with 1 ≤ a, 1 ≤ b, Squarefree b, and m = a ^ 2 * b ^ 3.

- **C17 (`ErdosMollinWalsh.sq_mul_cube_squarefree_unique` — supporting; uniqueness of canonical `a^2 * b^3` representation):**
  For all natural numbers a₁, b₁, a₂, b₂ with 1 ≤ a₁, 1 ≤ b₁, Squarefree b₁, 1 ≤ a₂, 1 ≤ b₂, Squarefree b₂, and a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3, we have a₁ = a₂ and b₁ = b₂.

- **C18 (`ErdosMollinWalsh.no_powerfulTriple_not_four_dvd` — supporting; 4-divisibility requirement):**
  For every natural number n, if ¬ 4 ∣ n, then ¬ IsPowerfulTriple n.

- **C19 (`ErdosMollinWalsh.outer_powerful_mod8_split` — main; Theorem 1.2(1) unconditional mod-8 outer-kernel split):**
  For all natural numbers n, a_m, b_m, a_p, b_p with 4 ≤ n, 4 ∣ n, Squarefree b_m, Squarefree b_p, n - 1 = a_m ^ 2 * b_m ^ 3, and n + 1 = a_p ^ 2 * b_p ^ 3, we have (n - 1).Coprime (n + 1), (n - 1).Coprime n, n.Coprime (n + 1), b_m.Coprime b_p, Squarefree (b_m * b_p), (b_m * b_p) % 8 = 7, 7 ≤ b_m * b_p, n - 1 ≠ y ^ (2 * r) for all natural numbers y and r ≥ 1, and either (8 ∣ n, b_m % 8 = 7, b_p % 8 = 1, and 7 ≤ b_m) or (n % 8 = 4, b_m % 8 = 3, b_p % 8 = 5, 3 ≤ b_m, 5 ≤ b_p, 15 ≤ b_m * b_p, ¬ Nat.Prime (b_m * b_p), and n + 1 ≠ y ^ (2 * r) for all natural numbers y and r ≥ 1).

- **C20 (`ErdosMollinWalsh.no_even_power_pred_powerfulTriple` — main; Theorem 1.2(1) predecessor even-power exclusion):**
  For all natural numbers n, y, r with 1 ≤ r and n - 1 = y ^ (2 * r), we have ¬ IsPowerfulTriple n.

- **C21 (`ErdosMollinWalsh.no_adjacent_squares_powerfulTriple` — main; Theorem 1.4(1) unconditional adjacent-squares exclusion):**
  For all natural numbers n, x, y, if either (n - 1 = x ^ 2 ∧ n = y ^ 2) or (n = x ^ 2 ∧ n + 1 = y ^ 2), then ¬ IsPowerfulTriple n.

- **C22 (`ErdosMollinWalsh.no_adjacent_pure_powers_of_catalan_elim` — main, conditional on cited external literature hypothesis `CatalanHypothesis`; Theorem 1.4(1) adjacent pure-powers exclusion):**
  Assuming the cited external literature hypothesis CatalanHypothesis (Mihăilescu 2004), for every natural number n, if either (IsPurePower (n - 1) ∧ IsPurePower n) or (IsPurePower n ∧ IsPurePower (n + 1)), then ¬ IsPowerfulTriple n.

- **C23 (`ErdosMollinWalsh.no_squared_powerfulTriple_of_not_smaller` — main; Theorem 1.2(2) squared-powerful descent):**
  For every natural number m satisfying IsPowerful m, if ¬ (4 ∣ m ∧ 4 ≤ m ∧ m < m ^ 2 ∧ IsPowerfulTriple m ∧ IsPowerful (m ^ 2 + 1)), then ¬ IsPowerfulTriple (m ^ 2).

- **C24 (`ErdosMollinWalsh.no_minimal_powerfulTriple_even_power` — main; Theorem 1.2(2) unconditional least-center even-power exclusion):**
  For all natural numbers n, z, k, if ¬ IsPowerfulTriple n' holds for every n' < n, 2 ≤ k, and n = z ^ (2 * k), then ¬ IsPowerfulTriple n.

- **C25 (`ErdosMollinWalsh.isPowerful_and_four_dvd_two_pow_mul_iff` — supporting; exact `2^r * w` powerfulness and 4-divisibility criterion):**
  For all natural numbers r and w with IsPowerful w, the conjunction IsPowerful (2 ^ r * w) ∧ 4 ∣ 2 ^ r * w holds if and only if 2 ≤ r ∨ 2 ∣ w.

- **C26 (`ErdosMollinWalsh.no_four_pow_mul_sq_powerfulTriple_of_not_smaller` — main; Theorem 1.2(2) `4^r * w^2` squared-powerful descent):**
  For all natural numbers r and w with IsPowerful w and 2 ≤ r ∨ 2 ∣ w, if ¬ (2 ^ r * w < 4 ^ r * w ^ 2 ∧ IsPowerfulTriple (2 ^ r * w) ∧ IsPowerful (4 ^ r * w ^ 2 + 1)), then ¬ IsPowerfulTriple (4 ^ r * w ^ 2).

- **C27 (`ErdosMollinWalsh.r1_odd_w_counterexample` — supporting; sharp `r = 1` odd-`w` boundary counterexample):**
  We have IsPowerful 9, ¬ IsPowerful (2 ^ 1 * 9), IsPowerful 49, and ¬ IsPowerful (2 ^ 1 * 49).

### Group C: Chebyshev–Jacobi, Cube-Middle `FLT(3)`, & 54-Digit `n = 2^a` LTE Cascade (`C28`–`C37`)

- **C28 (`ErdosMollinWalsh.pell_chebyshev_invariance` — supporting; Pell–Chebyshev invariance):**
  For all integers d, x, y and every natural number k, if x ^ 2 - d * y ^ 2 = 1, then chebT k x ^ 2 - d * (y * chebU k x) ^ 2 = 1.

- **C29 (`ErdosMollinWalsh.chebT_growth_lower_bound` — supporting; Lemma 2.1(2) zero-float Chebyshev growth lower bound):**
  For every integer x ≥ 2 and every natural number k ≥ 1, we have x * (2 * x - 1) ^ (k - 1) ≤ chebT k x.

- **C30 (`ErdosMollinWalsh.chebyshev_jacobi_modulus` — main; Theorem 1.3(1) Chebyshev–Jacobi modulus construction):**
  For every integer x with 4 ≤ x and 4 ∣ x, every odd natural number k > 1, and every prime p dividing k with p % 8 = 3 ∨ p % 8 = 5, there exists an odd natural number M > 1 with M % 8 = 7, (M : ℤ) ∣ chebT k x + chebT (k / p) x, jacobiSym (chebT k x) M = -1, and jacobiSym (2 * chebT k x) M = -1.

- **C31 (`ErdosMollinWalsh.chebyshev_jacobi_not_sq_or_two_sq` — main; Theorem 1.3(1) square and twice-square obstruction):**
  For every integer x with 4 ≤ x and 4 ∣ x, every odd natural number k > 1, and every prime p dividing k with p % 8 = 3 ∨ p % 8 = 5, we have chebT k x ≠ X ^ 2 for all integers X and chebT k x ≠ 2 * Z ^ 2 for all integers Z.

- **C32 (`ErdosMollinWalsh.no_cube_middle_div_three` — supporting; Theorem 1.3(2) algebraic `FLT(3)` cube-middle elimination):**
  For all integers x ≥ 2 and t_j ≥ 4 with 4 ∣ t_j and 3 ∣ t_j, we have x ^ 3 ≠ t_j * (4 * t_j ^ 2 - 3).

- **C33 (`ErdosMollinWalsh.cube_middle_div3_impossible` — main; Theorem 1.3(2) Pell–Chebyshev cube-middle `FLT(3)` elimination):**
  For all integers x ≥ 2 and d_1 ≥ 4 with 4 ∣ d_1 and every odd natural number j with 3 ∣ chebT j d_1, we have x ^ 3 ≠ chebT (3 * j) d_1.

- **C34 (`ErdosMollinWalsh.no_power_of_two_two_pow_exp` — supporting; exclusion of `2^(2^s)` middles):**
  For every natural number s, ¬ IsPowerfulTriple (2 ^ (2 ^ s)).

- **C35 (`ErdosMollinWalsh.no_power_of_two_even_descent` — supporting; even-exponent descent for `2^a`):**
  For every natural number s and odd natural number u, if ¬ (3 ≤ u ∧ IsPowerfulTriple (2 ^ u)), then ¬ IsPowerfulTriple (2 ^ (2 ^ s * u)).

- **C36 (`ErdosMollinWalsh.no_power_of_two_powerfulTriple_not_dvd_54_digit` — main; Theorem 1.4(2) 17-prime 54-digit forced LTE divisor):**
  For every natural number a, if 236292118378493202900985395194819406113736590850368283 does not divide a, then ¬ IsPowerfulTriple (2 ^ a).

- **C37 (`ErdosMollinWalsh.no_power_of_two_powerfulTriple_le_10_pow_7e52` — main; Theorem 1.4(2) unconditional hypothetical power-of-two triple-center lower bound):**
  For every natural number a, if 2 ^ a ≤ 10 ^ (3 * (236292118378493202900985395194819406113736590850368283 / 10)), then ¬ IsPowerfulTriple (2 ^ a).

### Group D: Pell Wing-1, `10^6` Sieve, ABC Cutoffs, & Hensel Stabilization (`k ≥ 2`) (`C38`–`C58`)

- **C38 (`ErdosMollinWalsh.chebT_rank_amplification` — main; Lemma 2.1(3) multi-witness Chebyshev rank amplification):**
  For all odd natural numbers k₀ and m, prime q, and integer x, if chebT k₀ x % (q : ℤ) = 0, chebT k₀ x % ((q : ℤ) ^ 2) ≠ 0, and chebT (k₀ * m) x % ((q : ℤ) ^ 2) = 0, then (q : ℤ) ∣ (m : ℤ).

- **C39 (`ErdosMollinWalsh.pell_wing1_t1_sq_bounds` — supporting; Lemma 2.1(2b) Pell Wing-1 `T_1^2` lower bounds):**
  For all natural numbers d ≥ 1, u1 ≥ 1, d' = d / d.gcd u1, and integer t1 satisfying t1 ^ 2 - (d : ℤ) * (u1 : ℤ) ^ 2 = 1, we have d' ≤ d, (d : ℤ) < t1 ^ 2, and (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * t1 ^ 2.

- **C40 (`ErdosMollinWalsh.wing1_analytic_gt_250000` — main; Theorem 2.2 analytic Wing-1 bound for admissible parameters with `d > 250,000`):**
  For all natural numbers d > 250000 and odd d' with 3 ≤ d' ≤ d, and every integer T_1 ≥ 1 satisfying (d : ℤ) ^ 3 < (d' : ℤ) ^ 2 * T_1 ^ 2, we have (10 : ℤ) ^ 23 < chebT d' T_1.

- **C41 (`ErdosMollinWalsh.wing1_d7_k7_not_powerful` — supporting; concrete Wing-1 refutation `(d, k) = (7, 7)`):**
  We have (8 : ℤ) ^ 2 - 7 * (3 : ℤ) ^ 2 = 1, chebT 7 8 = 130576328, 29 ∣ 130576328, ¬ 29 ^ 2 ∣ 130576328, ¬ IsPowerful 130576328, and ¬ IsPowerfulTriple 130576328.

- **C42 (`ErdosMollinWalsh.wing1_d15_k15_not_powerful` — supporting; concrete Wing-1 refutation `(d, k) = (15, 15)`):**
  We have (4 : ℤ) ^ 2 - 15 * (1 : ℤ) ^ 2 = 1, chebT 15 4 = 13837575261124, 19 ∣ 13837575261124, ¬ 19 ^ 2 ∣ 13837575261124, ¬ IsPowerful 13837575261124, and ¬ IsPowerfulTriple 13837575261124.

- **C43 (`ErdosMollinWalsh.wing1_d7_k21_not_powerful` — supporting; concrete Wing-1 refutation `(d, k) = (7, 21)`):**
  We have chebT 21 8 = 8905398244301708746029224, 11 ∣ 8905398244301708746029224, ¬ 11 ^ 2 ∣ 8905398244301708746029224, ¬ IsPowerful 8905398244301708746029224, and ¬ IsPowerfulTriple 8905398244301708746029224.

- **C44 (`ErdosMollinWalsh.no_powerfulTriple_le_million` — main; in-kernel exclusion of natural centers `n ≤ 10^6`):**
  For every natural number n ≤ 10 ^ 6, ¬ IsPowerfulTriple n.

- **C45 (`ErdosMollinWalsh.no_fourth_power_powerfulTriple_le_trillion` — main; in-kernel exclusion of fourth-power centers `z^4 ≤ 10^{12}`):**
  For every natural number z with z ^ 4 ≤ 10 ^ 12, ¬ IsPowerfulTriple (z ^ 4).

- **C46 (`ErdosMollinWalsh.no_powerfulTriple_violating_abc_global_slack` — main; Theorem 3.1(1) global radical-slack ABC cutoff):**
  For every natural number n, if n ^ 6 ≤ 196 * rad (n * (n ^ 2 - 1)) ^ 4, then ¬ IsPowerfulTriple n.

- **C47 (`ErdosMollinWalsh.even_sq_sub_one_ne_cube` — main; Theorem 3.1(2) unconditional elimination of `n^2 - 1 = d^3`):**
  For every even natural number n ≥ 2 and every natural number d, n ^ 2 - 1 ≠ d ^ 3.

- **C48 (`ErdosMollinWalsh.radPrimeToD_cubed_le_sq_of_isPowerful` — supporting; Theorem 3.1(3) non-vacuity of restricted cofactor regime):**
  For every natural number m satisfying IsPowerful m and every natural number d, radPrimeToD m d ^ 3 ≤ rad m ^ 3 and rad m ^ 3 ≤ m ^ 2.

- **C49 (`ErdosMollinWalsh.no_powerfulTriple_violating_abc_restricted_reyssat` — main; Theorem 3.1(3) restricted-radical cofactor ABC cutoff `q > 12/7`):**
  For all natural numbers n, d, m with 1 ≤ d, Squarefree d, 1 ≤ m, n ^ 2 - 1 = d ^ 3 * m ^ 2, radPrimeToD m d ^ 3 ≤ m ^ 2, and n ^ 14 ≤ rad (n * (n ^ 2 - 1)) ^ 12, we have ¬ IsPowerfulTriple n.

- **C50 (`ErdosMollinWalsh.no_mth_power_powerfulTriple_violating_abc_cutoff` — main; both-wing `m`-th power middle ABC cutoff with factor `7^m`):**
  For all natural numbers z and m with 1 ≤ m, if (z ^ (2 * m)) ^ (m + 1) ≤ 7 ^ m * rad (z ^ m * (z ^ (2 * m) - 1)) ^ (2 * m), then ¬ IsPowerfulTriple (z ^ m).

- **C51 (`ErdosMollinWalsh.no_fifth_power_powerfulTriple_violating_reyssat` — main; both-wing `m ≥ 5` ABC cutoff `q > 5/3`):**
  For all natural numbers z and m with 5 ≤ m, if (z ^ (2 * m)) ^ 3 ≤ rad (z ^ m * (z ^ (2 * m) - 1)) ^ 5, then ¬ IsPowerfulTriple (z ^ m).

- **C52 (`ErdosMollinWalsh.reyssat_abc_comparison` — supporting; exact integer-power Reyssat ABC comparison):**
  We have 2 + 3 ^ 10 * 109 = 23 ^ 5, (23 ^ 5) ^ 7 < 15042 ^ 12, and (23 ^ 5) ^ 3 < 15042 ^ 5.

- **C53 (`ErdosMollinWalsh.mem_localAdmissible_iff_exists_lift` — supporting; positive-lift equivalence for `localAdmissible`):**
  For every prime p, every natural number k ≥ 2, and every residue r : ZMod (p ^ k), we have r ∈ localAdmissible p k if and only if there exists a natural number N ≥ 1 with (N : ZMod (p ^ k)) = r such that none of N - 1, N, or N + 1 is divisible by p without being divisible by p ^ 2.

- **C54 (`ErdosMollinWalsh.hensel_stabilization_all_k` — main; Theorem 3.2 universal Hensel stabilization for every `k ≥ 2`):**
  For all natural numbers p ≥ 2 and k ≥ 2, (localAdmissible p k).card = (localAdmissible p 2).card * p ^ (k - 2).

- **C55 (`ErdosMollinWalsh.hensel_local_count_two` — supporting; Theorem 3.2 `p = 2` Hensel count for `k ≥ 2`):**
  For every natural number k ≥ 2, (localAdmissible 2 k).card = 2 ^ (k - 2) and 4 * (localAdmissible 2 k).card = 2 ^ k.

- **C56 (`ErdosMollinWalsh.hensel_local_count_odd_prime` — main; Theorem 3.2 odd-prime Hensel stabilization count for `k ≥ 2`):**
  For every prime p ≥ 3 and every natural number k ≥ 2, (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ (k - 2), 3 ≤ p ^ 2 - 3 * p + 3, and p ^ 2 * (localAdmissible p k).card = (p ^ 2 - 3 * p + 3) * p ^ k.

- **C57 (`ErdosMollinWalsh.sieve_density_milestones` — supporting; exact CRT sieve density milestones):**
  In ℚ, (1 / 4 : ℚ) * oddLocalDensity 3 = 1 / 12, (1 / 4 : ℚ) * oddLocalDensity 3 * oddLocalDensity 5 = 13 / 300, and (1 / 4 : ℚ) * oddLocalDensity 3 * oddLocalDensity 5 * oddLocalDensity 7 = 403 / 14700.

- **C58 (`ErdosMollinWalsh.sieve_density_997_finset` — main; Theorem 3.2 pure-`Finset` CRT local density product through prime `P = 997`):**
  Setting δ := (1 / 4 : ℚ) * ((Finset.range 998).filter fun p => 3 ≤ p ∧ Nat.Prime p).prod oddLocalDensity, we have 0 < δ, 818 * δ ≤ 1, 1 < 819 * δ, and 800 * δ < 1.

---

## Section 2: External Literature Hypothesis, Cited Background, Compute-Scale Scope, & Open Problem Fence

1. **Cited external literature hypothesis (`external_literature_not_in_mathlib`):**
   - `ErdosMollinWalsh.CatalanHypothesis` (`C22`, `no_adjacent_pure_powers_of_catalan_elim`): states Preda Mihăilescu's theorem (*"Primary cyclotomic units and a proof of Catalan's conjecture"*, *J. Reine Angew. Math.* **572** (2004), 167–195, `doi:10.1515/crll.2004.048`) as an explicit `Prop` premise (zero custom axioms). Adjacent squares are excluded unconditionally in `C21` (`no_adjacent_squares_powerfulTriple`).
2. **Cited background outside the compared package (Pell fundamental-solution generation):**
   - Positive-solution generation from the fundamental Pell solution (Sentance 1981; Mollin & Walsh 1986) is cited separately outside the compared package. The compared theorems (`C30`, `C31`, `C33`, `C40`) take the displayed parameters explicitly; `C28` proves forward invariance only, and the package does not compare a proof of fundamental-solution generation or its identification with the `chebT` and `chebU` recurrences.
3. **External compute-scale certificates (`external_compute_scale`, see `../BARRIERS.md`):**
   - Bundled deterministic zero-float Python computations certified in `evidence/` (`m1_receipt.json`, SHA-256 `bbfc25d7eebc8d0f5948bc373169f0a50472fc925aab64f6c122b36e0efa69dd`) outside this Lean kernel package: continued-fraction Pell Wing-1 scan to `D_max = 250,000` (`25,334` squarefree kernels `d ≡ 7 mod 8`, `17,595` even-`T_1` kernels, `7,739` odd-`T_1` kernels, zero even-`T_1` Wing-2 kernels); exhaustive two-wing `B^3` Python sieve to `10^{11}` (`102,944` survivors checked, zero triples); 18-kernel multi-witness ladders (including `d = 4,099,215` up to `> 10^{159,127}`); and independent Python cross-check of the 17-prime 54-digit LTE divisor (which is itself proved in-kernel in `C36`–`C37`). None of the external Python scans or witness ladders are claimed as Lean-proved.
4. **Open problem (`open_problem`):**
   - The general Erdős–Mollin–Walsh Conjecture (Erdős Problem `#364`: no natural `n ≥ 2` satisfies `IsPowerfulTriple n`) remains open.

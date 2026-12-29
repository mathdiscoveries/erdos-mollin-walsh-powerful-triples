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
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.GaussLemma

public import Mathlib.Tactic.ComputeDegree

/-!
# Sharp Function-Field / Polynomial EMW & 3-AP Wronskian Barrier

Formalizes the polynomial Wronskian barriers and extremal saturation witnesses for
consecutive powerful polynomials and coprime powerful arithmetic progressions.
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

1. **Powerful Polynomials (`IsPowerfulPoly`) & Base-Change Equivalences**:
   - `IsPowerfulPoly (F : K[X]) := F ≠ 0 ∧ ∀ r : K, F.eval r = 0 → 2 ≤ F.rootMultiplicity r`.
   - Over algebraically closed `K`: equivalence (`isPowerfulPoly_iff_forall_irreducible_sq_dvd`)
     with `F ≠ 0` and every irreducible factor of `F` in `K[X]` having multiplicity `≥ 2` (`q ^ 2 ∣ F`), and
     degree lower bound `2 ≤ F.natDegree` for non-constant powerful polynomials.
   - Characteristic-0 base change (`isPowerfulPoly_map_algebraMap_iff`) from any field `K` of
     characteristic `0` (such as `ℚ`) to an algebraically closed extension `L` (such as `ℂ`),
     plus Gauss-lemma characterization over `ℤ[X]` (`isPowerfulPoly_map_intCast_iff_primitive_sq_dvd`)
     and powerfulness after complexification of `A ^ 2 * B ^ 3` for nonzero `A` and `B` (`isPowerfulPoly_map_intCast_of_sq_mul_cube`).
2. **Constant-Shift Impossibility (`no_two_powerful_constant_shifts`,
   `no_powerful_consecutive_int_poly`, `no_powerful_triple_int_poly`)**:
   - Over an algebraically closed field `K` of characteristic `0`, no non-constant `P : K[X]`
     (`1 ≤ P.natDegree`) has two powerful constant shifts `P + C c₁` and `P + C c₂` (`c₁ ≠ c₂`).
   - For nonconstant `P : ℤ[X]`, after `Polynomial.map (Int.castRingHom ℂ)` the pair `P - 1, P + 1`
     cannot both be powerful, ruling out the triple `P - 1, P, P + 1` as well.
3. **3-AP & `k`-Term AP Wronskian Bounds (`wronskian_coprime_powerful_3ap_bound`,
   `wronskian_coprime_powerful_kap_le_three`)**:
   - Exact polynomial Wronskian `polyWronskian P Δ = Δ * P.derivative - Δ.derivative * P` of
     degree `P.natDegree + Δ.natDegree - 1` over a characteristic-zero field whenever `Δ ≠ 0` and `Δ.natDegree < P.natDegree`.
   - For `Δ ≠ 0`, `deg Δ < deg P` and coprime powerful 3-APs `(P - Δ, P, P + Δ)` over an algebraically closed field `K` of characteristic `0`:
     `3 * ((P.natDegree + 1) / 2) ≤ P.natDegree + Δ.natDegree - 1`, giving
     `(P.natDegree + 1) / 2 + 1 ≤ Δ.natDegree` generally and
     `(P.natDegree + 1) / 2 + 2 ≤ Δ.natDegree` whenever `Odd P.natDegree` (excluding
     `P.natDegree ∈ {1, 2, 3, 5}`).
   - Over the same field with `Δ ≠ 0`, for `k`-term coprime powerful APs `P + j * Δ` (`0 ≤ j < k`, `Δ.natDegree < P.natDegree`):
     `k ≤ 3` (`no_four_term_coprime_powerful_poly_ap`).
4. **Sharp `(4, 3)` Saturation Witness (`P_4_3`, `Δ_4_3`, `sharp_4_3_wronskian_witness`)**:
   - `P_4_3 = (X ^ 2 + 1) ^ 2` and `Δ_4_3 = 4 * X * (X ^ 2 - 1)` in `ℤ[X]` satisfy
     `P_4_3 ∓ Δ_4_3 = (X ^ 2 ∓ 2 * X - 1) ^ 2`, exact Wronskian factorization
     `4 * (X ^ 2 + 1) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)`, degrees `(4, 3)`,
     pairwise coprimality over `ℂ[X]`, and `IsPowerfulPoly` for all three terms over `ℂ[X]`.
-/

@[expose] public section

namespace ErdosMollinWalsh

open Polynomial
open scoped BigOperators

/-! ## 1. `IsPowerfulPoly` and Algebraic / Base-Change Characterizations -/

/-- A polynomial `F : K[X]` is powerful if `F ≠ 0` and every root of `F` in `K` has
multiplicity at least `2`. Over an algebraically closed field `K`, this is equivalent to `F ≠ 0` and every
irreducible factor of `F` in `K[X]` dividing `F` to multiplicity `≥ 2`. -/
def IsPowerfulPoly {K : Type*} [CommRing K] (F : K[X]) : Prop :=
  F ≠ 0 ∧ ∀ r : K, F.eval r = 0 → 2 ≤ F.rootMultiplicity r

/-- Non-zero constant polynomials are vacuously powerful. -/
theorem isPowerfulPoly_C {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    IsPowerfulPoly (C c) := by
  refine ⟨C_ne_zero.mpr hc, fun r hr => ?_⟩
  rw [eval_C] at hr
  exact absurd hr hc

/-- `IsPowerfulPoly` is closed under multiplication over any field. -/
theorem isPowerfulPoly_mul {K : Type*} [Field K] {F G : K[X]}
    (hF : IsPowerfulPoly F) (hG : IsPowerfulPoly G) :
    IsPowerfulPoly (F * G) := by
  refine ⟨mul_ne_zero hF.1 hG.1, fun r hr => ?_⟩
  rw [eval_mul, mul_eq_zero] at hr
  rw [rootMultiplicity_mul (mul_ne_zero hF.1 hG.1)]
  rcases hr with hrF | hrG
  · have := hF.2 r hrF; omega
  · have := hG.2 r hrG; omega

/-- Any power `F ^ m` (`m ≥ 2`) of a non-zero polynomial `F` over a field is powerful. -/
theorem isPowerfulPoly_pow {K : Type*} [Field K] {F : K[X]} {m : ℕ}
    (hF : F ≠ 0) (hm : 2 ≤ m) :
    IsPowerfulPoly (F ^ m) := by
  refine ⟨pow_ne_zero m hF, fun r hr => ?_⟩
  rw [eval_pow] at hr
  have hrF : F.eval r = 0 := (pow_eq_zero_iff (by omega)).mp hr
  have hdvd1 : X - C r ∣ F := dvd_iff_isRoot.mpr hrF
  have hdvd_m : (X - C r) ^ m ∣ F ^ m := pow_dvd_pow_of_dvd hdvd1 m
  have hdvd_2 : (X - C r) ^ 2 ∣ F ^ m := (pow_dvd_pow (X - C r) hm).trans hdvd_m
  exact (le_rootMultiplicity_iff (pow_ne_zero m hF)).mpr hdvd_2

/-- Every `A ^ 2 * B ^ 3` with `A, B ≠ 0` over a field is `IsPowerfulPoly`. -/
theorem isPowerfulPoly_sq_mul_cube {K : Type*} [Field K] {A B : K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    IsPowerfulPoly (A ^ 2 * B ^ 3) :=
  isPowerfulPoly_mul (isPowerfulPoly_pow hA (by norm_num)) (isPowerfulPoly_pow hB (by norm_num))

/-- Over an algebraically closed field `K`, `IsPowerfulPoly F` holds iff `F ≠ 0` and every
irreducible polynomial `q : K[X]` dividing `F` satisfies `q ^ 2 ∣ F`. -/
theorem isPowerfulPoly_iff_forall_irreducible_sq_dvd {K : Type*} [Field K] [IsAlgClosed K]
    (F : K[X]) :
    IsPowerfulPoly F ↔ F ≠ 0 ∧ ∀ q : K[X], Irreducible q → q ∣ F → q ^ 2 ∣ F := by
  constructor
  · rintro ⟨hF0, hroots⟩
    refine ⟨hF0, fun q hq hqF => ?_⟩
    have hdeg1 : q.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible K hq
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by rw [hdeg1]; exact one_ne_zero)
    have hXr_dvd_q : X - C r ∣ q := dvd_iff_isRoot.mpr hr
    rcases hXr_dvd_q with ⟨u, hu⟩
    have hu_unit : IsUnit u := by
      rcases hq.isUnit_or_isUnit hu with hXr_unit | hu_u
      · exfalso
        exact (irreducible_X_sub_C r).not_isUnit hXr_unit
      · exact hu_u
    have hrF : F.eval r = 0 := by
      rcases hqF with ⟨g, rfl⟩
      rw [hu, eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_mul]
    have hmult : 2 ≤ F.rootMultiplicity r := hroots r hrF
    have hXr2_dvd_F : (X - C r) ^ 2 ∣ F := (le_rootMultiplicity_iff hF0).mp hmult
    have hq2_eq : q ^ 2 = (X - C r) ^ 2 * u ^ 2 := by rw [hu]; ring
    rw [hq2_eq]
    rcases hXr2_dvd_F with ⟨w, hw⟩
    rcases hu_unit.pow 2 with ⟨v, hv⟩
    refine ⟨(↑v⁻¹ : K[X]) * w, ?_⟩
    rw [← hv, hw]
    ring_nf
    simp
  · rintro ⟨hF0, hirr⟩
    refine ⟨hF0, fun r hr => ?_⟩
    have hXr_dvd : X - C r ∣ F := dvd_iff_isRoot.mpr hr
    have hXr2 : (X - C r) ^ 2 ∣ F := hirr (X - C r) (irreducible_X_sub_C r) hXr_dvd
    exact (le_rootMultiplicity_iff hF0).mpr hXr2

/-- Over an algebraically closed field, any non-constant powerful polynomial has degree `≥ 2`. -/
theorem two_le_natDegree_of_isPowerfulPoly {K : Type*} [Field K] [IsAlgClosed K]
    {F : K[X]} (hF : IsPowerfulPoly F) (hnc : 1 ≤ F.natDegree) :
    2 ≤ F.natDegree := by
  have hdeg_ne : F.degree ≠ 0 := by
    rw [degree_eq_natDegree hF.1]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root F hdeg_ne
  have hm : 2 ≤ F.rootMultiplicity r := hF.2 r hr
  have hdvd : (X - C r) ^ 2 ∣ F := (le_rootMultiplicity_iff hF.1).mp hm
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hF.1
  have hdeg_Xr2 : ((X - C r) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

/-- Every nonzero polynomial `F : K[X]` whose base-change vanishes at `r : L` has an irreducible factor
`q ∣ F` in `K[X]` whose base-change also vanishes at `r`. -/
theorem exists_irreducible_dvd_eval_map_eq_zero {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {F : K[X]} {r : L} (hF0 : F ≠ 0) (hr : (F.map f).eval r = 0) :
    ∃ q : K[X], Irreducible q ∧ q ∣ F ∧ (q.map f).eval r = 0 := by
  suffices ∀ n : ℕ, ∀ G : K[X], G.natDegree = n → G ≠ 0 → (G.map f).eval r = 0 →
      ∃ q : K[X], Irreducible q ∧ q ∣ G ∧ (q.map f).eval r = 0 from
    this F.natDegree F rfl hF0 hr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hdeg hG0 hrG
    have hnot_unit : ¬ IsUnit G := by
      intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨c, hc, hGc⟩
      rw [← hGc, map_C, eval_C] at hrG
      exact (f.injective.ne hc.ne_zero) (by simpa using hrG)
    by_cases hirr : Irreducible G
    · exact ⟨G, hirr, dvd_refl G, hrG⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      rcases hirr hnot_unit with ⟨A, B, rfl, hnA, hnB⟩
      have hA0 : A ≠ 0 := left_ne_zero_of_mul hG0
      have hB0 : B ≠ 0 := right_ne_zero_of_mul hG0
      have hdegA_pos : 0 < A.natDegree :=
        Nat.pos_of_ne_zero fun h0 => hnA <| by
          have hu : IsUnit (C A.leadingCoeff) :=
            isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hA0))
          rw [leadingCoeff, h0] at hu
          rwa [eq_C_of_natDegree_eq_zero h0]
      have hdegB_pos : 0 < B.natDegree :=
        Nat.pos_of_ne_zero fun h0 => hnB <| by
          have hu : IsUnit (C B.leadingCoeff) :=
            isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr hB0))
          rw [leadingCoeff, h0] at hu
          rwa [eq_C_of_natDegree_eq_zero h0]
      have hdeg_mul : (A * B).natDegree = A.natDegree + B.natDegree := natDegree_mul hA0 hB0
      rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hrG
      rcases hrG with hrA | hrB
      · obtain ⟨q, hq_irr, hqA, hqr⟩ := ih A.natDegree (by omega) A rfl hA0 hrA
        exact ⟨q, hq_irr, hqA.trans (dvd_mul_right A B), hqr⟩
      · obtain ⟨q, hq_irr, hqB, hqr⟩ := ih B.natDegree (by omega) B rfl hB0 hrB
        exact ⟨q, hq_irr, hqB.trans (dvd_mul_left B A), hqr⟩

/-- Characteristic-0 base change: for a field `K` of characteristic `0` and an algebraically closed
extension `L / K`, `F.map (algebraMap K L)` is `IsPowerfulPoly` iff `F ≠ 0` and every irreducible
factor `q : K[X]` of `F` satisfies `q ^ 2 ∣ F`. -/
theorem isPowerfulPoly_map_algebraMap_iff {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] [IsAlgClosed L] (F : K[X]) :
    IsPowerfulPoly (F.map (algebraMap K L)) ↔
      F ≠ 0 ∧ ∀ q : K[X], Irreducible q → q ∣ F → q ^ 2 ∣ F := by
  classical
  have hinj : Function.Injective (algebraMap K L) := RingHom.injective (algebraMap K L)
  constructor
  · rintro ⟨hmap0, hroots⟩
    have hF0 : F ≠ 0 := fun h => hmap0 (by simp [h])
    refine ⟨hF0, fun q hq hqF => ?_⟩
    by_contra hnot_sq
    rcases hqF with ⟨G, rfl⟩
    have hq_not_dvd_G : ¬ q ∣ G := by
      rintro ⟨H, rfl⟩
      exact hnot_sq ⟨H, by ring⟩
    have hcop : IsCoprime q G :=
      (Irreducible.coprime_iff_not_dvd hq).mpr hq_not_dvd_G
    have hcopL : IsCoprime (q.map (algebraMap K L)) (G.map (algebraMap K L)) :=
      hcop.map (mapRingHom (algebraMap K L))
    have hq_deg_pos : 0 < q.degree := degree_pos_of_irreducible hq
    have hqL_deg_ne : (q.map (algebraMap K L)).degree ≠ 0 := by
      rw [degree_map_eq_of_injective hinj]
      exact ne_of_gt hq_deg_pos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (q.map (algebraMap K L)) hqL_deg_ne
    have hr_prod : ((q * G).map (algebraMap K L)).eval r = 0 := by
      rw [Polynomial.map_mul, eval_mul, show (q.map (algebraMap K L)).eval r = 0 from hr, zero_mul]
    have hm_ge2 : 2 ≤ ((q * G).map (algebraMap K L)).rootMultiplicity r := hroots r hr_prod
    have hsepL : (q.map (algebraMap K L)).Separable := hq.separable.map
    have hmult_q_le1 : (q.map (algebraMap K L)).rootMultiplicity r ≤ 1 := by
      rw [← count_roots]
      exact Polynomial.count_roots_le_one hsepL r
    have hrG_ne0 : (G.map (algebraMap K L)).eval r ≠ 0 := by
      intro hrG
      rcases hcopL with ⟨u, v, huv⟩
      have heval := congr_arg (Polynomial.eval r) huv
      have hq_ev : (q.map (algebraMap K L)).eval r = 0 := hr
      simp [hq_ev, hrG] at heval
    have hmult_G_eq0 : (G.map (algebraMap K L)).rootMultiplicity r = 0 :=
      rootMultiplicity_eq_zero hrG_ne0
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hm_ge2
    omega
  · rintro ⟨hF0, hirr⟩
    have hmap0 : F.map (algebraMap K L) ≠ 0 :=
      Polynomial.map_ne_zero_iff hinj |>.mpr hF0
    refine ⟨hmap0, fun r hr => ?_⟩
    obtain ⟨q, hq_irr, hq_dvd, hq_ev⟩ :=
      exists_irreducible_dvd_eval_map_eq_zero (algebraMap K L) hF0 hr
    have hq2_dvd : q ^ 2 ∣ F := hirr q hq_irr hq_dvd
    have hqL2_dvd : (q.map (algebraMap K L)) ^ 2 ∣ F.map (algebraMap K L) := by
      rw [← Polynomial.map_pow]
      exact Polynomial.map_dvd (algebraMap K L) hq2_dvd
    have hXr_dvd_qL : X - C r ∣ q.map (algebraMap K L) := dvd_iff_isRoot.mpr hq_ev
    have hXr2_dvd_FL : (X - C r) ^ 2 ∣ F.map (algebraMap K L) :=
      (pow_dvd_pow_of_dvd hXr_dvd_qL 2).trans hqL2_dvd
    exact (le_rootMultiplicity_iff hmap0).mpr hXr2_dvd_FL

/-- Specialization of `isPowerfulPoly_map_algebraMap_iff` to `ℚ[X]` mapped into `ℂ[X]`. -/
theorem isPowerfulPoly_map_ratCast_complex_iff (F : ℚ[X]) :
    IsPowerfulPoly (F.map (algebraMap ℚ ℂ)) ↔
      F ≠ 0 ∧ ∀ q : ℚ[X], Irreducible q → q ∣ F → q ^ 2 ∣ F :=
  isPowerfulPoly_map_algebraMap_iff F

/-- Gauss-lemma characterization over `ℤ[X]`: `F.map (Int.castRingHom ℂ)` is `IsPowerfulPoly` iff
`F ≠ 0` and every primitive irreducible `q : ℤ[X]` dividing `F` satisfies `q ^ 2 ∣ F`. -/
theorem isPowerfulPoly_map_intCast_iff_primitive_sq_dvd (F : ℤ[X]) :
    IsPowerfulPoly (F.map (Int.castRingHom ℂ)) ↔
      F ≠ 0 ∧ ∀ q : ℤ[X], q.IsPrimitive → Irreducible q → q ∣ F → q ^ 2 ∣ F := by
  have hmap_comp : F.map (Int.castRingHom ℂ) =
      (F.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [hmap_comp, isPowerfulPoly_map_ratCast_complex_iff]
  have hinjQ : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  constructor
  · rintro ⟨hFQ0, hirrQ⟩
    have hF0 : F ≠ 0 := fun h => hFQ0 (by simp [h])
    refine ⟨hF0, fun q hq_prim hq_irr hqF => ?_⟩
    have hqQ_irr : Irreducible (q.map (Int.castRingHom ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq_prim).mp hq_irr
    have hqQ_dvd : q.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) :=
      Polynomial.map_dvd (Int.castRingHom ℚ) hqF
    have hqQ2_dvd := hirrQ _ hqQ_irr hqQ_dvd
    rw [← Polynomial.map_pow] at hqQ2_dvd
    have hq2_prim : (q ^ 2).IsPrimitive := by
      rw [sq]
      exact hq_prim.mul hq_prim
    exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (q ^ 2) F hq2_prim).mpr hqQ2_dvd
  · rintro ⟨hF0, hirrZ⟩
    refine ⟨Polynomial.map_ne_zero_iff hinjQ |>.mpr hF0, fun Q hQ_irr hQ_dvd => ?_⟩
    set N := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q
    set q := N.primPart
    have hQ0 : Q ≠ 0 := hQ_irr.ne_zero
    have hq_prim : q.IsPrimitive := isPrimitive_primPart N
    obtain ⟨b, hb_mem, hb_eq⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q
    have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hN0 : N ≠ 0 := by
      intro hN
      have h1 : N.map (algebraMap ℤ ℚ) = (b : ℤ) • Q := hb_eq
      rw [hN, Polynomial.map_zero] at h1
      rcases smul_eq_zero.mp h1.symm with hb_z | hQ_z
      · exact hb0 hb_z
      · exact hQ0 hQ_z
    have hN_content0 : N.content ≠ 0 := content_eq_zero_iff.not.mpr hN0
    have hcQ0 : (N.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN_content0
    have hbQ0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    set α : ℚ := (N.content : ℚ) / ((b : ℤ) : ℚ)
    have hα0 : α ≠ 0 := div_ne_zero hcQ0 hbQ0
    have hQ_eq : q.map (Int.castRingHom ℚ) * C α = Q := by
      have hN_decomp : C N.content * q = N := N.eq_C_content_mul_primPart.symm
      have hmap_decomp : C (N.content : ℚ) * q.map (Int.castRingHom ℚ) =
          C ((b : ℤ) : ℚ) * Q := by
        have hm := congr_arg (Polynomial.map (Int.castRingHom ℚ)) hN_decomp
        rw [Polynomial.map_mul, map_C] at hm
        have hb_eq' : N.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * Q := by
          simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hb_eq
        simpa [hb_eq'] using hm
      calc
        q.map (Int.castRingHom ℚ) * C α
            = C (((b : ℤ) : ℚ)⁻¹) * (C (N.content : ℚ) * q.map (Int.castRingHom ℚ)) := by
              have hCα : C α = C (N.content : ℚ) * C (((b : ℤ) : ℚ)⁻¹) := by
                simp only [α, div_eq_mul_inv, C_mul]
              rw [hCα]; ring
        _ = C (((b : ℤ) : ℚ)⁻¹) * (C ((b : ℤ) : ℚ) * Q) := by rw [hmap_decomp]
        _ = C (((b : ℤ) : ℚ)⁻¹ * ((b : ℤ) : ℚ)) * Q := by rw [← mul_assoc, ← C_mul]
        _ = Q := by rw [inv_mul_cancel₀ hbQ0, C_1, one_mul]
    have huC : IsUnit (C α) := isUnit_C.mpr (IsUnit.mk0 α hα0)
    have hQ_assoc : Associated (q.map (Int.castRingHom ℚ)) Q := by
      rcases huC with ⟨u, hu⟩
      exact ⟨u, hu ▸ hQ_eq⟩
    have hqQ_irr : Irreducible (q.map (Int.castRingHom ℚ)) := hQ_assoc.irreducible_iff.mpr hQ_irr
    have hq_irr : Irreducible q :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq_prim).mpr hqQ_irr
    have hq_dvd_F : q ∣ F :=
      (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q F hq_prim).mpr (hQ_assoc.dvd.trans hQ_dvd)
    have hq2_dvd_F : q ^ 2 ∣ F := hirrZ q hq_prim hq_irr hq_dvd_F
    have hqQ2_dvd : (q.map (Int.castRingHom ℚ)) ^ 2 ∣ F.map (Int.castRingHom ℚ) := by
      rw [← Polynomial.map_pow]
      exact Polynomial.map_dvd (Int.castRingHom ℚ) hq2_dvd_F
    have hQ2_dvd_qQ2 : Q ^ 2 ∣ (q.map (Int.castRingHom ℚ)) ^ 2 := by
      refine ⟨C (α⁻¹ ^ 2), ?_⟩
      rw [← hQ_eq]
      calc
        (q.map (Int.castRingHom ℚ)) ^ 2
            = (q.map (Int.castRingHom ℚ)) ^ 2 * C ((α * α⁻¹) ^ 2) := by
              rw [mul_inv_cancel₀ hα0, one_pow, C_1, mul_one]
        _ = (q.map (Int.castRingHom ℚ)) ^ 2 * (C α ^ 2 * C (α⁻¹ ^ 2)) := by
              rw [mul_pow, C_mul, C_pow]
        _ = (q.map (Int.castRingHom ℚ) * C α) ^ 2 * C (α⁻¹ ^ 2) := by ring
    exact hQ2_dvd_qQ2.trans hqQ2_dvd

/-- If `F = A ^ 2 * B ^ 3` in `ℤ[X]` with `A ≠ 0` and `B ≠ 0`, then `F.map (Int.castRingHom ℂ)`
is `IsPowerfulPoly`. -/
theorem isPowerfulPoly_map_intCast_of_sq_mul_cube {F A B : ℤ[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hF : F = A ^ 2 * B ^ 3) :
    IsPowerfulPoly (F.map (Int.castRingHom ℂ)) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  subst hF
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
  exact isPowerfulPoly_sq_mul_cube
    (Polynomial.map_ne_zero_iff hinj |>.mpr hA)
    (Polynomial.map_ne_zero_iff hinj |>.mpr hB)

/-! ## 2. Root-Multiplicity & Derivative / Wronskian Sum Lemmas -/

/-- Exact derivative degree & non-vanishing in characteristic `0` when `1 ≤ P.natDegree`. -/
theorem derivative_ne_zero_and_natDegree {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hP : 1 ≤ P.natDegree) :
    P.derivative ≠ 0 ∧ P.derivative.natDegree = P.natDegree - 1 ∧
      P.derivative.coeff (P.natDegree - 1) = (P.natDegree : K) * P.leadingCoeff := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hP
  have hcast : ((P.natDegree - 1 : ℕ) : K) + 1 = (P.natDegree : K) := by
    norm_cast
    omega
  have hcoeff : P.derivative.coeff (P.natDegree - 1) = (P.natDegree : K) * P.leadingCoeff := by
    rw [coeff_derivative, Nat.sub_add_cancel hP, hcast, leadingCoeff, mul_comm]
  have htop_ne : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hP0)
  have hd_ne0 : P.derivative ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at htop_ne; exact htop_ne rfl
  have hd_le : P.derivative.natDegree ≤ P.natDegree - 1 := natDegree_derivative_le P
  have hd_ge : P.natDegree - 1 ≤ P.derivative.natDegree := le_natDegree_of_ne_zero htop_ne
  exact ⟨hd_ne0, le_antisymm hd_le hd_ge, hcoeff⟩

/-- For any polynomial `W : K[X]` and any finite set `T : Finset K`, the sum of root
multiplicities of `W` across `T` is at most `W.natDegree`. -/
theorem sum_rootMultiplicity_le_natDegree {K : Type*} [Field K] [DecidableEq K]
    {W : K[X]} (T : Finset K) :
    ∑ a ∈ T, W.rootMultiplicity a ≤ W.natDegree := by
  have hfilt_card : (W.roots.filter (· ∈ T)).card = ∑ a ∈ T, W.roots.count a := by
    induction T using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      have hfilt : W.roots.filter (· ∈ insert x s) =
          Multiset.replicate (W.roots.count x) x + W.roots.filter (· ∈ s) := by
        ext y
        rw [Multiset.count_filter, Multiset.count_add, Multiset.count_replicate,
          Multiset.count_filter]
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · have hx_ne : x ≠ y := Ne.symm hyx
          simp [hyx, hx_ne]
      rw [hfilt, Multiset.card_add, Multiset.card_replicate, Finset.sum_insert hx, ih]
  calc
    ∑ a ∈ T, W.rootMultiplicity a
        = ∑ a ∈ T, W.roots.count a := Finset.sum_congr rfl fun a _ => (count_roots W).symm
    _ = (W.roots.filter (· ∈ T)).card := hfilt_card.symm
    _ ≤ W.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ ≤ W.natDegree := Polynomial.card_roots' W

/-- Over an algebraically closed field `K`, for any `F : K[X]`, the sum of root
multiplicities over `F.roots.toFinset` equals `F.natDegree`. -/
theorem sum_rootMultiplicity_roots_eq_natDegree {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (F : K[X]) :
    ∑ a ∈ F.roots.toFinset, F.rootMultiplicity a = F.natDegree := by
  calc
    ∑ a ∈ F.roots.toFinset, F.rootMultiplicity a
        = ∑ a ∈ F.roots.toFinset, F.roots.count a :=
          Finset.sum_congr rfl fun a _ => (count_roots F).symm
    _ = F.roots.card := Multiset.toFinset_sum_count_eq F.roots
    _ = F.natDegree := IsAlgClosed.card_roots_eq_natDegree

/-- Over an algebraically closed field `K`, if `IsPowerfulPoly F`, then the sum of
`F.rootMultiplicity a - 1` over distinct roots `a` of `F` is at least `(F.natDegree + 1) / 2`. -/
theorem powerfulPoly_sum_pred_rootMultiplicity_ge {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {F : K[X]} (hF : IsPowerfulPoly F) :
    (F.natDegree + 1) / 2 ≤ ∑ a ∈ F.roots.toFinset, (F.rootMultiplicity a - 1) := by
  set S := F.roots.toFinset
  have hm_ge2 : ∀ a ∈ S, 2 ≤ F.rootMultiplicity a := by
    intro a ha
    have ha_mem : a ∈ F.roots := Multiset.mem_toFinset.mp ha
    exact hF.2 a ((mem_roots hF.1).mp ha_mem)
  have hsum_deg : ∑ a ∈ S, F.rootMultiplicity a = F.natDegree :=
    sum_rootMultiplicity_roots_eq_natDegree F
  have hcard_bound : 2 * S.card ≤ F.natDegree := by
    calc
      2 * S.card = ∑ _a ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ S, F.rootMultiplicity a := Finset.sum_le_sum hm_ge2
      _ = F.natDegree := hsum_deg
  have hsum_sub : ∑ a ∈ S, (F.rootMultiplicity a - 1) + S.card = F.natDegree := by
    have hcard_one : S.card = ∑ _a ∈ S, 1 := by simp
    rw [hcard_one, ← Finset.sum_add_distrib]
    calc
      ∑ a ∈ S, (F.rootMultiplicity a - 1 + 1)
          = ∑ a ∈ S, F.rootMultiplicity a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have := hm_ge2 a ha; omega
      _ = F.natDegree := hsum_deg
  omega

/-- Coprime polynomials have disjoint root sets. -/
theorem disjoint_roots_toFinset_of_isCoprime {K : Type*} [Field K] [DecidableEq K]
    {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (hcop : IsCoprime F G) :
    Disjoint F.roots.toFinset G.roots.toFinset := by
  rw [Finset.disjoint_left]
  intro a haF haG
  have hrF : F.eval a = 0 := (mem_roots hF).mp (Multiset.mem_toFinset.mp haF)
  have hrG : G.eval a = 0 := (mem_roots hG).mp (Multiset.mem_toFinset.mp haG)
  rcases hcop with ⟨u, v, huv⟩
  have hev := congr_arg (Polynomial.eval a) huv
  simp [hrF, hrG] at hev

/-! ## 3. Theorem 7: Impossibility of Two Powerful Constant Shifts -/

/-- **Theorem 7 (Constant-Shift Impossibility; cf. Stothers 1981, Mason 1984)**:
Over an algebraically closed field `K` of characteristic `0`, no non-constant polynomial
`P : K[X]` (`1 ≤ P.natDegree`) has two distinct constants `c₁ ≠ c₂` making both `P + C c₁` and
`P + C c₂` powerful. -/
theorem no_two_powerful_constant_shifts {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hP : 1 ≤ P.natDegree) {c₁ c₂ : K} (hc : c₁ ≠ c₂) :
    ¬ (IsPowerfulPoly (P + C c₁) ∧ IsPowerfulPoly (P + C c₂)) := by
  classical
  rintro ⟨h1, h2⟩
  set F₁ := P + C c₁
  set F₂ := P + C c₂
  obtain ⟨hderiv_ne0, hderiv_deg, _⟩ := derivative_ne_zero_and_natDegree hP
  have hdeg1 : F₁.natDegree = P.natDegree := natDegree_add_C
  have hdeg2 : F₂.natDegree = P.natDegree := natDegree_add_C
  have hcop : IsCoprime F₁ F₂ := by
    refine ⟨C ((c₁ - c₂)⁻¹), -C ((c₁ - c₂)⁻¹), ?_⟩
    have hsub : F₁ - F₂ = C (c₁ - c₂) := by
      simp [F₁, F₂, map_sub]
    calc
      C (c₁ - c₂)⁻¹ * F₁ + -C (c₁ - c₂)⁻¹ * F₂
          = C (c₁ - c₂)⁻¹ * (F₁ - F₂) := by ring
      _ = C ((c₁ - c₂)⁻¹ * (c₁ - c₂)) := by rw [hsub, ← C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hc), C_1]
  have hdisj : Disjoint F₁.roots.toFinset F₂.roots.toFinset :=
    disjoint_roots_toFinset_of_isCoprime h1.1 h2.1 hcop
  have hle1 : ∀ a ∈ F₁.roots.toFinset, F₁.rootMultiplicity a - 1 ≤
      P.derivative.rootMultiplicity a := by
    intro a _
    have hd : F₁.derivative = P.derivative := by simp [F₁]
    rw [← hd]
    exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero F₁ a
      (hd.symm ▸ hderiv_ne0)
  have hle2 : ∀ a ∈ F₂.roots.toFinset, F₂.rootMultiplicity a - 1 ≤
      P.derivative.rootMultiplicity a := by
    intro a _
    have hd : F₂.derivative = P.derivative := by simp [F₂]
    rw [← hd]
    exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero F₂ a
      (hd.symm ▸ hderiv_ne0)
  have hb1 := powerfulPoly_sum_pred_rootMultiplicity_ge h1
  have hb2 := powerfulPoly_sum_pred_rootMultiplicity_ge h2
  rw [hdeg1] at hb1
  rw [hdeg2] at hb2
  have htot : (P.natDegree + 1) / 2 + (P.natDegree + 1) / 2 ≤ P.derivative.natDegree := by
    calc
      (P.natDegree + 1) / 2 + (P.natDegree + 1) / 2
          ≤ (∑ a ∈ F₁.roots.toFinset, (F₁.rootMultiplicity a - 1)) +
            (∑ a ∈ F₂.roots.toFinset, (F₂.rootMultiplicity a - 1)) := add_le_add hb1 hb2
      _ ≤ (∑ a ∈ F₁.roots.toFinset, P.derivative.rootMultiplicity a) +
          (∑ a ∈ F₂.roots.toFinset, P.derivative.rootMultiplicity a) :=
            add_le_add (Finset.sum_le_sum hle1) (Finset.sum_le_sum hle2)
      _ = ∑ a ∈ F₁.roots.toFinset ∪ F₂.roots.toFinset, P.derivative.rootMultiplicity a :=
            (Finset.sum_union hdisj).symm
      _ ≤ P.derivative.natDegree := sum_rootMultiplicity_le_natDegree _
  omega

/-- Over an algebraically closed field `K` of characteristic `0`, no non-constant polynomial `P`
makes `(P - 1, P, P + 1)` simultaneously powerful. -/
theorem no_powerful_consecutive_poly {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hP : 1 ≤ P.natDegree) :
    ¬ (IsPowerfulPoly (P - 1) ∧ IsPowerfulPoly P ∧ IsPowerfulPoly (P + 1)) := by
  rintro ⟨hm1, _, hp1⟩
  have hm1' : IsPowerfulPoly (P + C (-1 : K)) := by
    simpa [sub_eq_add_neg] using hm1
  have hp1' : IsPowerfulPoly (P + C (1 : K)) := by
    simpa using hp1
  exact no_two_powerful_constant_shifts P hP (by norm_num : (-1 : K) ≠ 1) ⟨hm1', hp1'⟩

/-- **Integer Polynomial EMW Barrier (`Lemma 9` over `ℤ[X]`)**:
No non-constant integer polynomial `P : ℤ[X]` (`1 ≤ P.natDegree`) makes `(P - 1)` and `(P + 1)`
simultaneously powerful over `ℂ[X]`. -/
theorem no_powerful_consecutive_int_poly (P : ℤ[X]) (hP : 1 ≤ P.natDegree) :
    ¬ (IsPowerfulPoly ((P - 1).map (Int.castRingHom ℂ)) ∧
       IsPowerfulPoly ((P + 1).map (Int.castRingHom ℂ))) := by
  rintro ⟨hm1, hp1⟩
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdegC : 1 ≤ (P.map (Int.castRingHom ℂ)).natDegree := by
    rwa [natDegree_map_eq_of_injective hinj]
  have hm1' : IsPowerfulPoly (P.map (Int.castRingHom ℂ) + C (-1 : ℂ)) := by
    simpa [Polynomial.map_sub, sub_eq_add_neg] using hm1
  have hp1' : IsPowerfulPoly (P.map (Int.castRingHom ℂ) + C (1 : ℂ)) := by
    simpa [Polynomial.map_add] using hp1
  exact no_two_powerful_constant_shifts (P.map (Int.castRingHom ℂ)) hdegC
    (by norm_num : (-1 : ℂ) ≠ 1) ⟨hm1', hp1'⟩

/-- Corollary over `ℤ[X]` for the consecutive polynomial triple `(P - 1, P, P + 1)`. -/
theorem no_powerful_triple_int_poly (P : ℤ[X]) (hP : 1 ≤ P.natDegree) :
    ¬ (IsPowerfulPoly ((P - 1).map (Int.castRingHom ℂ)) ∧
       IsPowerfulPoly (P.map (Int.castRingHom ℂ)) ∧
       IsPowerfulPoly ((P + 1).map (Int.castRingHom ℂ))) := by
  rintro ⟨hm1, _, hp1⟩
  exact no_powerful_consecutive_int_poly P hP ⟨hm1, hp1⟩

/-! ## 4. Polynomial Wronskian & Theorems 11 and 15 (`k`-Term AP Bound) -/

/-- The polynomial Wronskian `W(P, Δ) := Δ * P' - Δ' * P`. -/
noncomputable def polyWronskian {R : Type*} [CommRing R] (P Δ : R[X]) : R[X] :=
  Δ * P.derivative - Δ.derivative * P

/-- Shift invariance of `polyWronskian`: `W(P + c Δ, Δ) = W(P, Δ)`. -/
theorem polyWronskian_add_C_mul {R : Type*} [CommRing R] (P Δ : R[X]) (c : R) :
    polyWronskian (P + C c * Δ) Δ = polyWronskian P Δ := by
  unfold polyWronskian
  rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

/-- Over a field of characteristic `0`, whenever `Δ ≠ 0` and `Δ.natDegree < P.natDegree`,
`polyWronskian P Δ ≠ 0` and `(polyWronskian P Δ).natDegree = P.natDegree + Δ.natDegree - 1`. -/
theorem polyWronskian_ne_zero_and_natDegree {K : Type*} [Field K] [CharZero K]
    {P Δ : K[X]} (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree) :
    polyWronskian P Δ ≠ 0 ∧
      (polyWronskian P Δ).natDegree = P.natDegree + Δ.natDegree - 1 := by
  set D := P.natDegree
  set d := Δ.natDegree
  have hD_pos : 1 ≤ D := by omega
  have hP0 : P ≠ 0 := by intro h; simp [D, h] at hD_pos
  obtain ⟨hPd0, hPd_deg, hPd_coeff⟩ := derivative_ne_zero_and_natDegree hD_pos
  have hPd_lc : P.derivative.leadingCoeff = (D : K) * P.leadingCoeff := by
    rw [leadingCoeff, hPd_deg, hPd_coeff]
  have hterm1_deg : (Δ * P.derivative).natDegree = D + d - 1 := by
    rw [natDegree_mul hΔ0 hPd0, hPd_deg]
    omega
  have hterm1_coeff : (Δ * P.derivative).coeff (D + d - 1) =
      (D : K) * Δ.leadingCoeff * P.leadingCoeff := by
    rw [← hterm1_deg, ← leadingCoeff, leadingCoeff_mul, hPd_lc]
    ring
  by_cases hd_zero : d = 0
  · have hΔ_eq : Δ = C (Δ.coeff 0) := eq_C_of_natDegree_eq_zero hd_zero
    have hΔd0 : Δ.derivative = 0 := by rw [hΔ_eq, derivative_C]
    have hW_eq : polyWronskian P Δ = Δ * P.derivative := by
      simp [polyWronskian, hΔd0]
    rw [hW_eq]
    exact ⟨mul_ne_zero hΔ0 hPd0, hterm1_deg⟩
  · have hd_pos : 1 ≤ d := by omega
    obtain ⟨hΔd0, hΔd_deg, hΔd_coeff⟩ := derivative_ne_zero_and_natDegree hd_pos
    have hΔd_lc : Δ.derivative.leadingCoeff = (d : K) * Δ.leadingCoeff := by
      rw [leadingCoeff, hΔd_deg, hΔd_coeff]
    have hterm2_deg : (Δ.derivative * P).natDegree = D + d - 1 := by
      rw [natDegree_mul hΔd0 hP0, hΔd_deg]
      omega
    have hterm2_coeff : (Δ.derivative * P).coeff (D + d - 1) =
        (d : K) * Δ.leadingCoeff * P.leadingCoeff := by
      rw [← hterm2_deg, ← leadingCoeff, leadingCoeff_mul, hΔd_lc]
    have hW_coeff : (polyWronskian P Δ).coeff (D + d - 1) =
        ((D : K) - (d : K)) * Δ.leadingCoeff * P.leadingCoeff := by
      unfold polyWronskian
      rw [coeff_sub, hterm1_coeff, hterm2_coeff]
      ring
    have hsub_ne : (D : K) - (d : K) ≠ 0 := by
      intro hsub
      have hEq : (D : K) = (d : K) := sub_eq_zero.mp hsub
      have : D = d := Nat.cast_injective hEq
      omega
    have hW_top_ne : (polyWronskian P Δ).coeff (D + d - 1) ≠ 0 := by
      rw [hW_coeff]
      exact mul_ne_zero (mul_ne_zero hsub_ne (leadingCoeff_ne_zero.mpr hΔ0))
        (leadingCoeff_ne_zero.mpr hP0)
    have hW_ne0 : polyWronskian P Δ ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hW_top_ne; exact hW_top_ne rfl
    have hW_deg_le : (polyWronskian P Δ).natDegree ≤ D + d - 1 := by
      unfold polyWronskian
      exact (natDegree_sub_le _ _).trans (max_le (le_of_eq hterm1_deg) (le_of_eq hterm2_deg))
    have hW_deg_ge : D + d - 1 ≤ (polyWronskian P Δ).natDegree :=
      le_natDegree_of_ne_zero hW_top_ne
    exact ⟨hW_ne0, le_antisymm hW_deg_le hW_deg_ge⟩

/-- When `polyWronskian P Δ ≠ 0`, its multiplicity at a root of multiplicity `m` of `P + C c * Δ`
is at least `m - 1`. A simple root need not be a Wronskian root. -/
theorem rootMultiplicity_sub_one_le_polyWronskian {K : Type*} [Field K]
    {P Δ : K[X]} (c a : K) (hW0 : polyWronskian P Δ ≠ 0) :
    (P + C c * Δ).rootMultiplicity a - 1 ≤ (polyWronskian P Δ).rootMultiplicity a := by
  set F := P + C c * Δ
  set m := F.rootMultiplicity a
  have hWF_eq : polyWronskian F Δ = polyWronskian P Δ := polyWronskian_add_C_mul P Δ c
  have hWF0 : polyWronskian F Δ ≠ 0 := hWF_eq.symm ▸ hW0
  rw [← hWF_eq]
  have hdvd_F : (X - C a) ^ m ∣ F := F.pow_rootMultiplicity_dvd a
  have hdvd_F_pred : (X - C a) ^ (m - 1) ∣ F :=
    (pow_dvd_pow (X - C a) (Nat.sub_le m 1)).trans hdvd_F
  have hdvd_Fd : (X - C a) ^ (m - 1) ∣ F.derivative :=
    pow_sub_one_dvd_derivative_of_pow_dvd hdvd_F
  have hdvd_W : (X - C a) ^ (m - 1) ∣ polyWronskian F Δ := by
    unfold polyWronskian
    exact dvd_sub (dvd_mul_of_dvd_right hdvd_Fd Δ) (dvd_mul_of_dvd_right hdvd_F_pred Δ.derivative)
  exact (le_rootMultiplicity_iff hWF0).mpr hdvd_W

/-- Distinct shifts `P + C c₁ * Δ` and `P + C c₂ * Δ` (`c₁ ≠ c₂`) of coprime `(P, Δ)` are coprime. -/
theorem isCoprime_linear_shifts {K : Type*} [Field K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) {c₁ c₂ : K} (hc : c₁ ≠ c₂) :
    IsCoprime (P + C c₁ * Δ) (P + C c₂ * Δ) := by
  rcases hcop with ⟨u, v, huv⟩
  set δ := (c₁ - c₂)⁻¹
  refine ⟨u * C (-c₂ * δ) + v * C δ, u * C (c₁ * δ) - v * C δ, ?_⟩
  have h1 : (C (-c₂ * δ)) + (C (c₁ * δ)) = 1 := by
    rw [← C_add]
    have : -c₂ * δ + c₁ * δ = (c₁ - c₂) * δ := by ring
    rw [this, mul_inv_cancel₀ (sub_ne_zero.mpr hc), C_1]
  have h2 : C (-c₂ * δ) * C c₁ + C (c₁ * δ) * C c₂ = 0 := by
    simp only [← C_mul, ← C_add]
    have : -c₂ * δ * c₁ + c₁ * δ * c₂ = 0 := by ring
    rw [this, C_0]
  have h3 : C δ * C c₁ - C δ * C c₂ = 1 := by
    simp only [← C_mul, ← C_sub]
    have : δ * c₁ - δ * c₂ = (c₁ - c₂) * δ := by ring
    rw [this, mul_inv_cancel₀ (sub_ne_zero.mpr hc), C_1]
  calc
    (u * C (-c₂ * δ) + v * C δ) * (P + C c₁ * Δ) +
        (u * C (c₁ * δ) - v * C δ) * (P + C c₂ * Δ)
        = u * (C (-c₂ * δ) + C (c₁ * δ)) * P +
          u * (C (-c₂ * δ) * C c₁ + C (c₁ * δ) * C c₂) * Δ +
          v * (C δ * C c₁ - C δ * C c₂) * Δ := by ring
    _ = u * P + v * Δ := by rw [h1, h2, h3]; ring
    _ = 1 := huv

/-- General Wronskian sum inequality for any finite set `S : Finset K` of powerful shifts
`P + C c * Δ` with `IsCoprime P Δ`, `Δ ≠ 0`, and `Δ.natDegree < P.natDegree`. -/
theorem wronskian_coprime_powerful_finset_bound {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]} (S : Finset K)
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hpow : ∀ c ∈ S, IsPowerfulPoly (P + C c * Δ)) :
    S.card * ((P.natDegree + 1) / 2) ≤ P.natDegree + Δ.natDegree - 1 := by
  classical
  obtain ⟨hW0, hWdeg⟩ := polyWronskian_ne_zero_and_natDegree hΔ0 hdlt
  have hdeg_shift : ∀ c ∈ S, (P + C c * Δ).natDegree = P.natDegree := by
    intro c _
    apply natDegree_add_eq_left_of_natDegree_lt
    exact (natDegree_C_mul_le c Δ).trans_lt hdlt
  have hpair_disj : Set.PairwiseDisjoint (↑S : Set K)
      (fun c => (P + C c * Δ).roots.toFinset) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact disjoint_roots_toFinset_of_isCoprime
      (hpow c₁ hc₁).1 (hpow c₂ hc₂).1 (isCoprime_linear_shifts hcop hne)
  calc
    S.card * ((P.natDegree + 1) / 2)
        = ∑ _c ∈ S, (P.natDegree + 1) / 2 := by simp
    _ = ∑ c ∈ S, ((P + C c * Δ).natDegree + 1) / 2 := by
          refine Finset.sum_congr rfl fun c hc => by rw [hdeg_shift c hc]
    _ ≤ ∑ c ∈ S, ∑ a ∈ (P + C c * Δ).roots.toFinset,
          ((P + C c * Δ).rootMultiplicity a - 1) :=
          Finset.sum_le_sum fun c hc => powerfulPoly_sum_pred_rootMultiplicity_ge (hpow c hc)
    _ ≤ ∑ c ∈ S, ∑ a ∈ (P + C c * Δ).roots.toFinset,
          (polyWronskian P Δ).rootMultiplicity a :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ =>
            rootMultiplicity_sub_one_le_polyWronskian c a hW0
    _ = ∑ a ∈ S.biUnion (fun c => (P + C c * Δ).roots.toFinset),
          (polyWronskian P Δ).rootMultiplicity a :=
          (Finset.sum_biUnion hpair_disj).symm
    _ ≤ (polyWronskian P Δ).natDegree := sum_rootMultiplicity_le_natDegree _
    _ = P.natDegree + Δ.natDegree - 1 := hWdeg

/-- **Theorem 11 (Wronskian Degree Inequality for Coprime Powerful 3-APs)**:
Over an algebraically closed field `K` of characteristic zero, if `P - Δ, P, P + Δ` are powerful
in `K[X]` with `IsCoprime P Δ`, `Δ ≠ 0` and `Δ.natDegree < P.natDegree`, then
`3 * ((P.natDegree + 1) / 2) ≤ P.natDegree + Δ.natDegree - 1`. -/
theorem wronskian_coprime_powerful_3ap_bound {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hm1 : IsPowerfulPoly (P - Δ)) (h0 : IsPowerfulPoly P) (hp1 : IsPowerfulPoly (P + Δ)) :
    3 * ((P.natDegree + 1) / 2) ≤ P.natDegree + Δ.natDegree - 1 := by
  classical
  set S : Finset K := {-1, 0, 1}
  have hcard : S.card = 3 := by
    have h10 : (-1 : K) ≠ 0 := by norm_num
    have h11 : (-1 : K) ≠ 1 := by norm_num
    have h01 : (0 : K) ≠ 1 := by norm_num
    simp [S, h10, h11, h01]
  rw [← hcard]
  refine wronskian_coprime_powerful_finset_bound S hcop hΔ0 hdlt ?_
  intro c hc
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · simpa [sub_eq_add_neg] using hm1
  · simpa using h0
  · simpa using hp1

/-- Over an algebraically closed field of characteristic zero, take coprime `P, Δ` with `Δ ≠ 0`
and `deg Δ < deg P`. If `P - Δ, P, P + Δ` are powerful, then `⌈D / 2⌉ + 1 ≤ deg Δ` for `D = deg P`. -/
theorem wronskian_coprime_powerful_3ap_deg_delta {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hm1 : IsPowerfulPoly (P - Δ)) (h0 : IsPowerfulPoly P) (hp1 : IsPowerfulPoly (P + Δ)) :
    (P.natDegree + 1) / 2 + 1 ≤ Δ.natDegree := by
  have hD2 : 2 ≤ P.natDegree := two_le_natDegree_of_isPowerfulPoly h0 (by omega)
  have hb := wronskian_coprime_powerful_3ap_bound hcop hΔ0 hdlt hm1 h0 hp1
  omega

/-- Over an algebraically closed field of characteristic zero, take coprime `P, Δ` with `Δ ≠ 0`
and `deg Δ < deg P`. If `P - Δ, P, P + Δ` are powerful, then `⌈D / 2⌉ + 2 ≤ deg Δ` for odd `D = deg P`. -/
theorem wronskian_coprime_powerful_3ap_odd_deg_delta {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hodd : Odd P.natDegree)
    (hm1 : IsPowerfulPoly (P - Δ)) (h0 : IsPowerfulPoly P) (hp1 : IsPowerfulPoly (P + Δ)) :
    (P.natDegree + 1) / 2 + 2 ≤ Δ.natDegree := by
  rcases hodd with ⟨r, hr⟩
  have hb := wronskian_coprime_powerful_3ap_bound hcop hΔ0 hdlt hm1 h0 hp1
  omega

/-- Over an algebraically closed field of characteristic zero, no coprime powerful 3-AP
`P - Δ, P, P + Δ` with `Δ ≠ 0` and `deg Δ < deg P` exists for `deg P ∈ {1, 2, 3, 5}`. -/
theorem no_coprime_powerful_3ap_deg_1_2_3_5 {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hdeg : P.natDegree = 1 ∨ P.natDegree = 2 ∨ P.natDegree = 3 ∨ P.natDegree = 5) :
    ¬ (IsPowerfulPoly (P - Δ) ∧ IsPowerfulPoly P ∧ IsPowerfulPoly (P + Δ)) := by
  rintro ⟨hm1, h0, hp1⟩
  have hD2 : 2 ≤ P.natDegree := two_le_natDegree_of_isPowerfulPoly h0 (by omega)
  have hb := wronskian_coprime_powerful_3ap_bound hcop hΔ0 hdlt hm1 h0 hp1
  rcases hdeg with h1 | h2 | h3 | h5 <;> omega

/-- **`k`-Term Coprime Powerful Polynomial AP Bound (`k ≤ 3`)**:
Over an algebraically closed field of characteristic zero, let `P, Δ` be coprime with `Δ ≠ 0`
and `deg Δ < deg P`. If `P + j * Δ` is powerful for every `0 ≤ j < k`, then `k ≤ 3`. -/
theorem wronskian_coprime_powerful_kap_le_three {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]} {k : ℕ}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree)
    (hpow : ∀ j : ℕ, j < k → IsPowerfulPoly (P + C (j : K) * Δ)) :
    k ≤ 3 := by
  classical
  by_contra hk
  have hk4 : 4 ≤ k := by omega
  set S : Finset K := (Finset.range k).image (fun j : ℕ => (j : K))
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hb := wronskian_coprime_powerful_finset_bound S hcop hΔ0 hdlt (by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    exact hpow j (Finset.mem_range.mp hj))
  rw [hcard] at hb
  have hmul : 4 * ((P.natDegree + 1) / 2) ≤ k * ((P.natDegree + 1) / 2) :=
    Nat.mul_le_mul_right _ hk4
  omega

/-- Over an algebraically closed field of characteristic zero, no coprime powerful four-term AP
`P, P + Δ, P + 2Δ, P + 3Δ` exists with `Δ ≠ 0` and `deg Δ < deg P`. -/
theorem no_four_term_coprime_powerful_poly_ap {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {P Δ : K[X]}
    (hcop : IsCoprime P Δ) (hΔ0 : Δ ≠ 0) (hdlt : Δ.natDegree < P.natDegree) :
    ¬ ∀ j : ℕ, j < 4 → IsPowerfulPoly (P + C (j : K) * Δ) := by
  intro hpow
  have hle := wronskian_coprime_powerful_kap_le_three hcop hΔ0 hdlt hpow
  omega

/-! ## 5. Exact `(4, 3)` Wronskian Saturation Witness over `ℤ[X]` and `ℂ[X]` -/

/-- Extremal degree-4 middle polynomial `P_4_3 = (X ^ 2 + 1) ^ 2` in `ℤ[X]`. -/
noncomputable def P_4_3 : ℤ[X] := (X ^ 2 + 1) ^ 2

/-- Extremal degree-3 common difference `4 * X * (X ^ 2 - 1)` in `ℤ[X]` (ASCII identifier). -/
noncomputable def Delta_4_3 : ℤ[X] := 4 * X * (X ^ 2 - 1)

/-- Extremal degree-3 common difference `Δ_4_3 = 4 * X * (X ^ 2 - 1)` in `ℤ[X]`. -/
noncomputable def Δ_4_3 : ℤ[X] := 4 * X * (X ^ 2 - 1)

/-- Exact square factorization `P_4_3 - Δ_4_3 = (X ^ 2 - 2 * X - 1) ^ 2` in `ℤ[X]`. -/
theorem P_4_3_sub_Δ_4_3 : P_4_3 - Δ_4_3 = (X ^ 2 - 2 * X - 1) ^ 2 := by
  unfold P_4_3 Δ_4_3; ring

/-- Exact square factorization `P_4_3 + Δ_4_3 = (X ^ 2 + 2 * X - 1) ^ 2` in `ℤ[X]`. -/
theorem P_4_3_add_Δ_4_3 : P_4_3 + Δ_4_3 = (X ^ 2 + 2 * X - 1) ^ 2 := by
  unfold P_4_3 Δ_4_3; ring

/-- Exact Wronskian saturation identity in `ℤ[X]`:
`Δ_4_3 * P_4_3' - Δ_4_3' * P_4_3 = 4 * (X ^ 2 + 1) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)`. -/
theorem wronskian_P_4_3_Δ_4_3 :
    Δ_4_3 * P_4_3.derivative - Δ_4_3.derivative * P_4_3 =
      4 * (X ^ 2 + 1) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) := by
  unfold P_4_3 Δ_4_3
  simp only [derivative_pow, derivative_add, derivative_sub, derivative_mul,
    derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
  ring

/-- `P_4_3.natDegree = 4`. -/
theorem natDegree_P_4_3 : P_4_3.natDegree = 4 := by
  have h1 : P_4_3 = X ^ 4 + 2 * X ^ 2 + 1 := by unfold P_4_3; ring
  have hmon : (X ^ 4 + 2 * X ^ 2 + 1 : ℤ[X]).coeff 4 = 1 := by
    simp [coeff_X_pow, coeff_one]
  have hle : P_4_3.natDegree ≤ 4 := by
    rw [h1]
    compute_degree!
  have hge : 4 ≤ P_4_3.natDegree := by
    rw [h1]
    exact le_natDegree_of_ne_zero (by rw [hmon]; exact one_ne_zero)
  omega

/-- `Δ_4_3.natDegree = 3`. -/
theorem natDegree_Δ_4_3 : Δ_4_3.natDegree = 3 := by
  have h1 : Δ_4_3 = 4 * X ^ 3 - 4 * X := by unfold Δ_4_3; ring
  have htop : (4 * X ^ 3 - 4 * X : ℤ[X]).coeff 3 = 4 := by
    simp [coeff_X_pow, coeff_X]
  have hle : Δ_4_3.natDegree ≤ 3 := by
    rw [h1]
    compute_degree!
  have hge : 3 ≤ Δ_4_3.natDegree := by
    rw [h1]
    exact le_natDegree_of_ne_zero (by rw [htop]; decide)
  omega

/-- `P_4_3` and `Δ_4_3` mapped into `ℂ[X]` are coprime. -/
theorem isCoprime_P_4_3_Δ_4_3_complex :
    IsCoprime (P_4_3.map (Int.castRingHom ℂ)) (Δ_4_3.map (Int.castRingHom ℂ)) := by
  have hP : P_4_3.map (Int.castRingHom ℂ) = (X ^ 2 + 1) ^ 2 := by
    unfold P_4_3; simp
  have hΔ : Δ_4_3.map (Int.castRingHom ℂ) = 4 * X * (X ^ 2 - 1) := by
    unfold Δ_4_3; simp
  rw [hP, hΔ]
  refine ⟨C (4 : ℂ)⁻¹ * (2 - X ^ 2) ^ 2,
    C (16 : ℂ)⁻¹ * ((2 * (2 - X ^ 2) * (X ^ 2 + 1) + X * (X ^ 3 - X)) * X), ?_⟩
  have hsixteen : (C (16 : ℂ)⁻¹ : ℂ[X]) * 4 = C (4 : ℂ)⁻¹ := by
    have : (4 : ℂ[X]) = C 4 := rfl
    rw [this, ← C_mul]; congr 1; norm_num
  have hbez : (2 - (X : ℂ[X]) ^ 2) ^ 2 * (X ^ 2 + 1) ^ 2 +
      ((2 * (2 - X ^ 2) * (X ^ 2 + 1) + X * (X ^ 3 - X)) * X) * (X * (X ^ 2 - 1)) = C 4 := by
    have h4 : (C 4 : ℂ[X]) = 4 := rfl
    rw [h4]; ring
  calc
    C (4 : ℂ)⁻¹ * (2 - X ^ 2) ^ 2 * (X ^ 2 + 1) ^ 2 +
        C (16 : ℂ)⁻¹ * ((2 * (2 - X ^ 2) * (X ^ 2 + 1) + X * (X ^ 3 - X)) * X) *
          (4 * X * (X ^ 2 - 1))
        = C (4 : ℂ)⁻¹ * ((2 - X ^ 2) ^ 2 * (X ^ 2 + 1) ^ 2) +
          (C (16 : ℂ)⁻¹ * 4) *
            (((2 * (2 - X ^ 2) * (X ^ 2 + 1) + X * (X ^ 3 - X)) * X) * (X * (X ^ 2 - 1))) := by
            ring
    _ = C (4 : ℂ)⁻¹ * ((2 - X ^ 2) ^ 2 * (X ^ 2 + 1) ^ 2 +
          ((2 * (2 - X ^ 2) * (X ^ 2 + 1) + X * (X ^ 3 - X)) * X) * (X * (X ^ 2 - 1))) := by
          rw [hsixteen, ← mul_add]
    _ = C (4 : ℂ)⁻¹ * C 4 := by rw [hbez]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ (by norm_num), C_1]

/-- Complete certification of the `(4, 3)` extremal 3-AP over `ℂ[X]`: degrees `(4, 3)` saturating
`Δ.natDegree = (P.natDegree + 1) / 2 + 1`, pairwise coprimality of `(P - Δ, P, P + Δ)`, and
`IsPowerfulPoly` for all three terms. -/
theorem sharp_4_3_wronskian_witness :
    let PC := P_4_3.map (Int.castRingHom ℂ)
    let ΔC := Δ_4_3.map (Int.castRingHom ℂ)
    PC.natDegree = 4 ∧
    ΔC.natDegree = 3 ∧
    ΔC.natDegree = (PC.natDegree + 1) / 2 + 1 ∧
    IsCoprime (PC - ΔC) PC ∧
    IsCoprime PC (PC + ΔC) ∧
    IsCoprime (PC - ΔC) (PC + ΔC) ∧
    IsPowerfulPoly (PC - ΔC) ∧
    IsPowerfulPoly PC ∧
    IsPowerfulPoly (PC + ΔC) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdegP : (P_4_3.map (Int.castRingHom ℂ)).natDegree = 4 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_P_4_3]
  have hdegΔ : (Δ_4_3.map (Int.castRingHom ℂ)).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_Δ_4_3]
  have hcop := isCoprime_P_4_3_Δ_4_3_complex
  set PC := P_4_3.map (Int.castRingHom ℂ)
  set ΔC := Δ_4_3.map (Int.castRingHom ℂ)
  have hcop_m1_0 : IsCoprime (PC - ΔC) PC := by
    simpa [sub_eq_add_neg] using isCoprime_linear_shifts hcop (by norm_num : (-1 : ℂ) ≠ 0)
  have hcop_0_p1 : IsCoprime PC (PC + ΔC) := by
    simpa using isCoprime_linear_shifts hcop (by norm_num : (0 : ℂ) ≠ 1)
  have hcop_m1_p1 : IsCoprime (PC - ΔC) (PC + ΔC) := by
    simpa [sub_eq_add_neg] using isCoprime_linear_shifts hcop (by norm_num : (-1 : ℂ) ≠ 1)
  have hpow_m1 : IsPowerfulPoly (PC - ΔC) := by
    have hsq : PC - ΔC = ((X : ℂ[X]) ^ 2 - 2 * X - 1) ^ 2 := by
      have h := congr_arg (Polynomial.map (Int.castRingHom ℂ)) P_4_3_sub_Δ_4_3
      simpa [PC, ΔC, Polynomial.map_sub, Polynomial.map_pow] using h
    rw [hsq]
    refine isPowerfulPoly_pow ?_ (by norm_num)
    intro h0
    have hc := congr_arg (fun Q : ℂ[X] => Q.coeff 2) h0
    simp [coeff_X_pow, coeff_X, coeff_one] at hc
  have hpow_0 : IsPowerfulPoly PC := by
    have hsq : PC = ((X : ℂ[X]) ^ 2 + 1) ^ 2 := by unfold PC P_4_3; simp
    rw [hsq]
    refine isPowerfulPoly_pow ?_ (by norm_num)
    intro h0
    have hc := congr_arg (fun Q : ℂ[X] => Q.coeff 2) h0
    simp [coeff_X_pow, coeff_one] at hc
  have hpow_p1 : IsPowerfulPoly (PC + ΔC) := by
    have hsq : PC + ΔC = ((X : ℂ[X]) ^ 2 + 2 * X - 1) ^ 2 := by
      have h := congr_arg (Polynomial.map (Int.castRingHom ℂ)) P_4_3_add_Δ_4_3
      simpa [PC, ΔC, Polynomial.map_add, Polynomial.map_pow] using h
    rw [hsq]
    refine isPowerfulPoly_pow ?_ (by norm_num)
    intro h0
    have hc := congr_arg (fun Q : ℂ[X] => Q.coeff 2) h0
    simp [coeff_X_pow, coeff_X, coeff_one] at hc
  exact ⟨hdegP, hdegΔ, by omega, hcop_m1_0, hcop_0_p1, hcop_m1_p1, hpow_m1, hpow_0, hpow_p1⟩

/-- Exact Wronskian saturation identity for `(P_4_3, Delta_4_3)` in `ℤ[X]`. -/
theorem wronskian_P_4_3_Delta_4_3 :
    Delta_4_3 * P_4_3.derivative - Delta_4_3.derivative * P_4_3 =
      4 * (X ^ 2 + 1) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) :=
  wronskian_P_4_3_Δ_4_3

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
    IsPowerfulPoly (PC + DC) :=
  sharp_4_3_wronskian_witness

end ErdosMollinWalsh

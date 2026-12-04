# Structural Exclusions, Polynomial Wronskian Barriers, and Power-of-Two Bounds for the Erdős–Mollin–Walsh Conjecture

Lean 4 + Mathlib formalization packaged for the Palomar Registry (`ErdosMollinWalsh`: `9` `.lean` files, `6,421` lines; `58 / 58` compared theorems in `Challenge.lean`, comprising `32` main and `26` supporting; `172` declarations separately axiom-checked in `ErdosMollinWalsh/Verify.lean`; `84` public theorems in `ErdosMollinWalsh/Sanity.lean` = `49` non-vacuity witnesses + `35` definition tests covering `13` of `14` public definitions; zero `sorry` in the proof implementation excluding the 58 specification placeholders in `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/erdos-mollin-walsh-powerful-triples
- **Repository:** https://github.com/mathdiscoveries/erdos-mollin-walsh-powerful-triples
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Scope & Frozen-File Errata

57 of the 58 compared theorems are 100% unconditional in pure-kernel Lean 4. One compared theorem (`no_adjacent_pure_powers_of_catalan_elim`) takes `CatalanHypothesis` (Mihăilescu 2004) as an explicit `Prop` hypothesis; adjacent squares are excluded unconditionally in `no_adjacent_squares_powerfulTriple`. The general Erdős–Mollin–Walsh Conjecture (`#364`: no natural `n ≥ 2` with `n - 1, n, n + 1` all powerful positive integers) remains open, positive-solution generation from the fundamental Pell solution is cited separately outside the compared package, and reported external zero-float Python computations are documented separately in `../BARRIERS.md`.

- **Frozen `Challenge.lean` synopsis erratum:** The frozen module header in `Challenge.lean` writes `"all 58 compared main theorems"`; the canonical count is **58 compared theorems, comprising 32 main and 26 supporting**.
- **Frozen `Sanity.lean` heading erratum:** The frozen section heading in `Sanity.lean` writes `"100% of Challenge.lean Surface"`; the section contains **35 definition tests covering 13 of 14 public definitions** (`CatalanHypothesis` is audited as a cited proposition, and `IsPowerfulTriple` has a conditional unfolding equivalence at `8` whose right side `IsPowerful 7` is false, plus negative instances).

## Prior Work and Antecedents

- **Paul Erdős**, *"Problems and results on number theoretic properties of consecutive integers and related questions"* (Proc. Fifth Manitoba Conf. Numerical Math. (1976), 25-44) — Poses Erdős Problem #364 on consecutive powerful triples.
- **W. A. Sentance**, *"Occurrences of consecutive odd powerful numbers"* (Amer. Math. Monthly 88 (1981), no. 4, 272-274) — Classical Pell characterization of consecutive odd powerful numbers.
- **W. W. Stothers**, *"Polynomial identities and Hauptmoduln"* (Quart. J. Math. Oxford Ser. (2) 32 (1981), 349-370) — Function-field ABC inequality; polynomial constant-shift impossibility (a consequence of Stothers-Mason) is independently proved in no_two_powerful_constant_shifts.
- **R. C. Mason**, *"Diophantine Equations over Function Fields"* (LMS Lecture Note Series 96, Cambridge Univ. Press (1984)) — Mason-Stothers polynomial ABC theorem background.
- **R. A. Mollin and P. G. Walsh**, *"A note on powerful numbers, quadratic fields and the Pellian"* (C. R. Math. Rep. Acad. Sci. Canada 8 (1986), no. 2, 109-114) — Formulates the Erdős–Mollin–Walsh conjecture and Pell reduction.
- **W. Ljunggren**, *"Zur Theorie der Gleichung x^2 + 1 = D y^4"* (Avh. Norske Vid. Akad. Oslo I (1942), no. 5, 1-27) — Classical square-Pell literature context for Chebyshev-Jacobi obstructions.
- **J. H. E. Cohn**, *"The Diophantine equation x^4 - D y^2 = 1 II"* (Acta Arith. 78 (1997), no. 4, 401-403) — Classical square-Pell literature context.
- **M. A. Bennett and P. G. Walsh**, *"The Diophantine equation b^2 X^4 - d Y^2 = 1"* (`https://doi.org/10.1090/S0002-9939-99-05041-8`) — Classical square-Pell literature context.
- **Preda Mihăilescu**, *"Primary cyclotomic units and a proof of Catalan's conjecture"* (`https://doi.org/10.1515/crll.2004.048`) — Theorem stated explicitly as CatalanHypothesis in no_adjacent_pure_powers_of_catalan_elim.
- **Wouter van Doorn**, *"Three-term arithmetic progressions of consecutive powerful numbers"* (`https://arxiv.org/abs/2605.06697`) — Integer 3-APs of powerful numbers context for the polynomial Wronskian barrier.
- **Berkay Yüksel Sayim**, *"Triples of Consecutive Powerful Numbers: Pell Addresses, a Height Inequality, and Witnesses"* (`https://doi.org/10.5281/zenodo.23271948`) — Preprint on triples of consecutive powerful numbers, Pell addresses, height inequalities, and witnesses; primary text verified and credited in the companion paper.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical statement comparison matched all `58 / 58` compared theorems; no Palomar registry submission has been made yet (independent mechanical Lean checking and automated editorial review apply upon submission).

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.

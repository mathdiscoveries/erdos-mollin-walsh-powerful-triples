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

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical statement comparison matched all `58 / 58` compared theorems; no Palomar registry submission has been made yet (independent mechanical Lean checking and automated editorial review apply upon submission).

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.

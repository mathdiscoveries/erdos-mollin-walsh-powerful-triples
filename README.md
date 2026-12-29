# Structural Exclusions, Polynomial Wronskian Barriers, and Power-of-Two Bounds for the Erdős–Mollin–Walsh Conjecture

Lean 4 + Mathlib formalization packaged for the Palomar Registry (`ErdosMollinWalsh`: `9` `.lean` files, `6,406` lines; `56/56` compared theorems in `Challenge.lean`, comprising `32` main and `24` supporting; `172` public theorems and lemmas explicitly listed in `ErdosMollinWalsh/Verify.lean`; `84` public theorems in `ErdosMollinWalsh/Sanity.lean` = `49` witness or domain checks (one omitting `CatalanHypothesis`) + `35` definition tests covering `13` of the `14` `Challenge.lean` public definitions; zero `sorry` in the proof implementation excluding the 56 specification placeholders in `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/erdos-mollin-walsh-powerful-triples
- **Repository:** https://github.com/mathdiscoveries/erdos-mollin-walsh-powerful-triples
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Scope

55 of the 56 compared theorems are 100% unconditional in pure-kernel Lean 4. One compared theorem (`no_adjacent_pure_powers_of_catalan_elim`) takes `CatalanHypothesis` (Mihăilescu 2004) as an explicit `Prop` hypothesis; adjacent squares are excluded unconditionally in `no_adjacent_squares_powerfulTriple`. The general Erdős–Mollin–Walsh Conjecture (`#364`: no natural `n ≥ 2` with `n - 1, n, n + 1` all powerful positive integers) remains open, positive-solution generation from the fundamental Pell solution is cited separately outside the compared package, and reported external zero-float Python computations are documented separately in the companion archive at `https://mathdiscoveries.org/results/erdos-mollin-walsh-powerful-triples` (outside this Lean repository snapshot).

- `Sanity.lean` contains **35 definition tests covering 13 of the 14 Challenge.lean public definitions** (`CatalanHypothesis` is audited as a cited proposition, and `IsPowerfulTriple` has a conditional unfolding equivalence at `8` whose right side `IsPowerful 7` is false, plus negative instances).

## Prior Work and Antecedents

- **Paul Erdős**, *"Problems and results on number theoretic properties of consecutive integers and related questions"* (Proc. Fifth Manitoba Conf. Numerical Math. (1976), 25-44) — Poses Erdős Problem #364 on consecutive powerful triples.
- **W. A. Sentance**, *"Occurrences of consecutive odd powerful numbers"* (Amer. Math. Monthly 88 (1981), no. 4, 272-274; `https://doi.org/10.1080/00029890.1981.11995246`) — Classical Pell characterization of consecutive odd powerful numbers.
- **W. W. Stothers**, *"Polynomial identities and Hauptmoduln"* (Quart. J. Math. Oxford Ser. (2) 32 (1981), no. 3, 349-370; `https://doi.org/10.1093/qmath/32.3.349`) — Function-field ABC inequality; polynomial constant-shift impossibility (a consequence of Stothers-Mason) is independently proved in no_two_powerful_constant_shifts.
- **R. C. Mason**, *"Diophantine Equations over Function Fields"* (LMS Lecture Note Series 96, Cambridge Univ. Press (1984)) — Mason-Stothers polynomial ABC theorem; polynomial constant-shift impossibility (a consequence of Stothers-Mason) is independently proved in no_two_powerful_constant_shifts.
- **R. A. Mollin and P. G. Walsh**, *"A note on powerful numbers, quadratic fields and the Pellian"* (C. R. Math. Rep. Acad. Sci. Canada 8 (1986), no. 2, 109-114) — Formulates the Erdős–Mollin–Walsh conjecture and Pell reduction.
- **W. Ljunggren**, *"Zur Theorie der Gleichung x^2 + 1 = D y^4"* (Avh. Norske Vid. Akad. Oslo I (1942), no. 5, 1-27) — Classical square-Pell literature context for Chebyshev-Jacobi obstructions.
- **J. H. E. Cohn**, *"The Diophantine equation x^4 - D y^2 = 1 II"* (Acta Arith. 78 (1997), no. 4, 401-403; `https://doi.org/10.4064/aa-78-4-401-403`) — Classical square-Pell literature context.
- **M. A. Bennett and P. G. Walsh**, *"The Diophantine equation b^2 X^4 - d Y^2 = 1"* (`https://doi.org/10.1090/S0002-9939-99-05041-8`) — Classical square-Pell literature context.
- **Preda Mihăilescu**, *"Primary cyclotomic units and a proof of Catalan's conjecture"* (`https://doi.org/10.1515/crll.2004.048`) — Theorem stated explicitly as CatalanHypothesis in no_adjacent_pure_powers_of_catalan_elim.
- **Wouter van Doorn**, *"Three-term arithmetic progressions of consecutive powerful numbers"* (`https://arxiv.org/abs/2605.06697`) — Integer 3-APs of powerful numbers context for the polynomial Wronskian barrier.
- **Berkay Yüksel Sayim**, *"Triples of Consecutive Powerful Numbers: Pell Addresses, a Height Inequality, and Witnesses"* (`https://doi.org/10.5281/zenodo.23271948`) — Preprint on triples of consecutive powerful numbers, Pell addresses, height inequalities, and witnesses; primary text verified and credited in the companion paper. C37 extends the range of exponents excluded for power-of-two centers in Sayim’s Proposition I.6.7. C39 and C40 adapt Sayim’s Pell-address method for the Wing-1 bounds. C24 uses a separate descent at a least center and complements the Pell-index restriction in Theorem I.5.4.
- **S. W. Golomb**, *"Powerful numbers"* (Amer. Math. Monthly 77 (1970), 848-852; `https://doi.org/10.1080/00029890.1970.11992598`) — Crossref metadata verified (full text unread). Definition of powerful numbers and consecutive powerful pairs.
- **D. T. Walker**, *"Consecutive integer pairs of powerful numbers and related Diophantine equations"* (Fibonacci Quart. 14 (1976), 111-116; `https://doi.org/10.1080/00150517.1976.12430562`) — Crossref metadata verified (full text unread). Early Pell-based infinite families of consecutive powerful pairs.
- **A. Reinhart**, *"A counterexample to the Pellian equation conjecture of Mordell"* (Acta Arith. 215 (2024), 85-95; `https://doi.org/10.4064/aa240214-3-4`, `https://arxiv.org/abs/2402.09827`) — Crossref and arXiv metadata/abstract verified. Search data for squarefree `d | U_1(d)` including `4,099,215`.
- **P. Bajpai, M. A. Bennett, and T. H. Chan**, *"Arithmetic progressions in squarefull numbers"* (Int. J. Number Theory 20 (2024), 19-45; `https://doi.org/10.1142/S1793042124500027`) — Crossref metadata verified (full text unread). Background on powerful-number arithmetic progressions and Erdős (1976) attribution.
- **T. H. Chan**, *"A note on three consecutive powerful numbers"* (Integers 25 (2025), Paper A7; `https://arxiv.org/abs/2503.21485`) — arXiv abstract and metadata verified directly. Cube-middle exclusions with single-prime outer factors.
- **J. She**, *"Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors"* (`https://arxiv.org/abs/2507.16828`, 2025) — arXiv abstract and metadata verified directly. Cube-middle exclusions with prime-square outer constraints.
- **T. D. Son**, *"A remark on three consecutive powerful numbers"* (Acta Math. Hungar. 178 (2026), 339-342; `https://doi.org/10.1007/s10474-026-01607-w`) — Crossref metadata verified (full text unread). Restricted cubic-part exclusions around `x^m +/- 1`.
- **W. Ma**, *"An elementary note on three consecutive powerful numbers"* (`https://arxiv.org/abs/2608.23418`, 2026) — arXiv abstract and metadata verified directly. Recent `m`-th power middle restrictions under prime-factor conditions.
- **I. Mian and S. Siddique**, *"A Kernel-Certified Verification of the Erdős-Mollin-Walsh Conjecture below 10^{14}"* (`https://arxiv.org/abs/2609.25011`, 2026) — arXiv abstract and metadata verified directly. Prior computational verification below `10^{14}` documented as background context.
- **OEIS Foundation Inc.**, *"Entry A076445: Powerful numbers k such that k + 2 is also powerful"* (`https://oeis.org/A076445`) — Verified via OEIS API. Distance-2 odd powerful pairs framing.
- **OEIS Foundation Inc.**, *"Entry A135735: Squarefree d dividing the fundamental unit coefficient U_1"* (`https://oeis.org/A135735`) — Verified via OEIS API. Wing-2 Pell kernel sequence up to `39,028,039,587,479`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local mechanical statement comparison matched all `56/56` compared theorems; no Palomar registry submission has been made yet (mechanical Lean checking and automated editorial review apply upon submission).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

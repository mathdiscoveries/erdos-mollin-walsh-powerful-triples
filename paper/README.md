# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float verifier for Erdos-Mollin-Walsh (#364). | Sections 1, 2, 4, 5, 6, 8 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. (Group B): Exclusion of adjacent pure powers inside a powerful triple assuming Catalan's conjecture (Mihailescu 2004) | Lean proof assuming Catalan's conjecture (Mihailescu 2004) Assuming the cited external literature hypothesis CatalanHypothesis (Mihăilescu 2004), for every natural number n, if either (IsPurePower (n - 1) ∧ IsPurePower n) or (IsPurePower n ∧ IsPurePower (n + 1)), then ¬ IsPowerfulTriple n. | none named |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Standalone zero-float exact Python verifier checking (4, 3) & (7, 6) polynomial Wronskians, mod-8 cases & r=1 guard, 60 Chebyshev-Jacobi pairs, 17-prime 54-digit LTE cascade, CF Pell scan to D_max=250,000 (25,334 kernels), direct two-wing scans to 10^6 and 10^11 (102,944 survivors), 18-kernel ladders (including Reinhart 4,099,215), Reyssat ABC inequalities, Hensel stabilization (p in {2,3,5,7,11}), and exact CRT density through P = 997.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `5afb9d1f2d58b5850f6dbaab9d7f7acb034d6d851e73b6f95ef04e175f5a36b5`; of this copy: `3db37bc944d3d412b1a0bf64d579beb977123604e8d0d5c2ed402284ae822791`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.

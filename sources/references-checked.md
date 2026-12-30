# Works read since the paper's edition

| Key | Citation | URL / DOI / ID | Accessed | Read Depth | Supported Claim |
|---|---|---|---|---|---|
| `reinhart2024` | A. Reinhart, *A counterexample to the Pellian equation conjecture of Mordell*, Acta Arith. **215** (2024), 85–95; arXiv:2402.09827. | `https://doi.org/10.4064/aa240214-3-4` | 2026-12-30 | Full text read of the preprint arXiv:2402.09827v2 (8 pp.); the published version was not opened | The kernel `4,099,215` of the companion ladder computation, and `701` dividing `x = T_1` exactly once there. |
| `miansiddique2026` | I. Mian and S. Siddique, *A Kernel-Certified Verification of the Erdős-Mollin-Walsh Conjecture below $10^{14}$* (2026). | `https://arxiv.org/abs/2609.25011` | 2026-12-30 | Full text read of arXiv:2609.25011v1 (13 pp.) | No three consecutive powerful numbers `n, n + 1, n + 2` with `n + 2 ≤ 10^14`, proved in Lean 4. |

# Cited places

```json
{
  "standard": "cited-places v1",
  "places": [
    {
      "key": "reinhart2024",
      "place": "Section 1",
      "opened": "https://arxiv.org/abs/2402.09827v2",
      "edition": "arXiv:2402.09827v2 (11 June 2024), p. 1; the published text in Acta Arith. 215 (2024) was not opened",
      "words": "1. Introduction, conjectures and terminology ... In this note, we extend the list of known squarefree integers d ∈ N≥2 with d | y to 21 members in total. ... (L1) 46, 430, 1817, 58254, 209991, 1752299, 3124318, 4099215"
    },
    {
      "key": "reinhart2024",
      "place": "Section 3",
      "opened": "https://arxiv.org/abs/2402.09827v2",
      "edition": "arXiv:2402.09827v2 (11 June 2024), pp. 5-6; the published text in Acta Arith. 215 (2024) was not opened",
      "words": "3. Examples and computational results ... If d = 4099215, then d does not satisfy (SC), since 701 ∈ P, 701 | x and 701^2 ∤ x."
    },
    {
      "key": "miansiddique2026",
      "place": "Section 1",
      "opened": "https://arxiv.org/abs/2609.25011v1",
      "edition": "arXiv:2609.25011v1 (29 July 2026), pp. 1-2",
      "words": "1 Introduction ... theorem Erdos364.no_powerful_triple_up_to_1e14 : ∀ n : N, n + 2 ≤ 10^14 → ¬ (Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2))"
    }
  ]
}
```

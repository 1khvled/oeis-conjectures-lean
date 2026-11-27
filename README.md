# OEIS Open Conjectures — Proofs, Disproofs & Lean 4 Formalizations

Resolutions of four open conjectures from the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/), verified exhaustively in Python (`scripts/verify_all.py`) with standalone Lean 4 modules (`OeisConjectures/`).

## Summary of Results

| OEIS | Conjecture Summary | Verdict | Key Result |
| :--- | :--- | :--- | :--- |
| **[A364906](https://oeis.org/A364906)** | Positions of `1`'s equal `A319319` (counted by `A319318`) | **DISPROVED** | Smallest counterexample `n = 1547 = 7 * 13 * 17`; infinite family `91 * p_{2k+1}` (`k ≥ 3`) |
| **[A362559](https://oeis.org/A362559)** | Partition of `n` has weighted sum divisible by `n` iff its reverse does | **PROVED** | Exact identity `wsum(y) + wsum(rev(y)) = (len(y) + 1) * sum(y)` |
| **[A386580](https://oeis.org/A386580)** | Normal multiset has distinct-run-lengths permutation iff it admits disjoint strict partitions | **PROVED** | Minimum-part-count pigeonhole merge bound + constructive block interleaving |
| **[A138904](https://oeis.org/A138904)** | Rotational symmetry counts of length-`n` binary expansions equal divisors of `n` | **PROVED** | Subgroup periodicity + explicit generator `(1 0^{p-1})^d` for `n = d * p` |

## Verification

### Python exhaustive checks
```bash
uv run python scripts/verify_all.py
```

### Lean 4 build
```bash
lake build
```

*(Lean 4 modules are standalone core Lean 4 with zero Mathlib dependencies and build cleanly with `lake build` under `leanprover/lean4:v4.36.0`.)*

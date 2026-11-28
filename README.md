# OEIS Open Conjectures — Machine-Checked Lean 4 Proofs & Disproofs

Complete, standalone Lean 4 resolutions of ten conjectures from the
[On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/),
accompanied by an executable witness binary, kernel axiom audit, Python
exhaustive verification suite, GitHub Actions CI, and a reproducible technical white paper.

```text
A364906 (DISPROVED): n = 1547 = 7 * 13 * 17, I(n) = [4, 6, 7], count = 1, inA319319 = false
A362559 (PROVED)   : wsum(y) + wsum(rev(y)) = (len(y) + 1) * sum(y)
A386580 (PROVED)   : HasDistinctRunPerm cs <-> HasDisjointStrictParts cs
A138904 (PROVED)   : (exists w, ValidBinWord n w /\ rotCount w = d) <-> 1 <= d /\ d | n
A368633 (PROVED)   : a(n) is odd iff n = 2^k - 1 for some k >= 0
A380710 (PROVED)   : a(n) is odd iff n = 0 or n = 2^k for some k >= 0
A326816 (PROVED)   : a(n) is odd iff n = 2^k for some k >= 0
A368634 (PROVED)   : a(n) is odd iff n = 2^k - 1 for some k >= 0
A368635 (PROVED)   : a(n) is odd iff n = 2^k - 1 for some k >= 0
A368629 (PROVED)   : a(n) is odd iff n = 2^k - 1 for some k >= 0
```

## Technical Report

**[Read the white paper (PDF) ->](paper/oeis_conjectures_whitepaper.pdf)**

## Summary of Modules

| Sequence | Verdict | Main Theorem | Module |
| :--- | :--- | :--- | :--- |
| **[A364906](https://oeis.org/A364906)** | **Disproved** (`n = 1547`, family `91 * p_{2k+1}`) | `OeisA364906.a364906_disproof` | [A364906.lean](OeisConjectures/A364906.lean) |
| **[A362559](https://oeis.org/A362559)** | **Proved** (reversal weighted-sum identity) | `OeisA362559.a362559_conjecture` | [A362559.lean](OeisConjectures/A362559.lean) |
| **[A386580](https://oeis.org/A386580)** | **Proved** (pigeonhole merge + interleaving) | `OeisA386580.a386580_conjecture` | [A386580.lean](OeisConjectures/A386580.lean) |
| **[A138904](https://oeis.org/A138904)** | **Proved** (subgroup periodicity + `(1 0^{p-1})^d`) | `OeisA138904.a138904_conjecture` | [A138904.lean](OeisConjectures/A138904.lean) |
| **[A368633](https://oeis.org/A368633)** | **Proved** (mod-2 Frobenius recurrence) | `OeisA368633.a368633_conjecture` | [A368633.lean](OeisConjectures/A368633.lean) |
| **[A380710](https://oeis.org/A380710)** | **Proved** (mod-2 quadratic/Frobenius recurrence) | `OeisA380710.a380710_conjecture` | [A380710.lean](OeisConjectures/A380710.lean) |
| **[A326816](https://oeis.org/A326816)** | **Proved** (bitwise-AND involution pairing) | `OeisA326816.a326816_conjecture` | [A326816.lean](OeisConjectures/A326816.lean) |
| **[A368634](https://oeis.org/A368634)** | **Proved** (mod-2 bisection/Catalan convolution) | `OeisA368634.a368634_conjecture` | [A368634.lean](OeisConjectures/A368634.lean) |
| **[A368635](https://oeis.org/A368635)** | **Proved** (mod-2 bisection/Catalan convolution) | `OeisA368635.a368635_conjecture` | [A368635.lean](OeisConjectures/A368635.lean) |
| **[A368629](https://oeis.org/A368629)** | **Proved** (mod-2 Frobenius/bisection recurrence) | `OeisA368629.a368629_conjecture` | [A368629.lean](OeisConjectures/A368629.lean) |

## Verification

The project uses core Lean `v4.36.0` (`Init` only; zero external dependencies, zero
`sorry` placeholders, zero `native_decide`, and zero custom axioms).

From the repository root, run:

```sh
lake build
lake env lean scripts/AxiomAudit.lean
lake exe oeis
python3 scripts/verify_all.py
```

### Axiom Report

- `OeisA364906.counterexample_1547_eq`, `counterexample_1547_factors`, `a364906_1547_gcd_collision`: **empty** (no axioms)
- `OeisA364906.a364906_disproof`, `OeisA362559.a362559_conjecture`: `[propext, Quot.sound]`
- `OeisA386580.a386580_conjecture`, `OeisA138904.a138904_conjecture`, `OeisA368633.a368633_conjecture`, `OeisA380710.a380710_conjecture`, `OeisA326816.a326816_conjecture`, `OeisA368634.a368634_conjecture`, `OeisA368635.a368635_conjecture`, `OeisA368629.a368629_conjecture`: `[propext, Classical.choice, Quot.sound]`

See [docs/SCOPE.md](docs/SCOPE.md) for the exact formalized scope and statements.

## License

Available under the [MIT license](LICENSE).

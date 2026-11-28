# OEIS Open Conjectures — Lean 4 Formalizations

This repository contains standalone, machine-checked Lean 4 resolutions of open conjectures from the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/). Each resolution is formalized in core Lean 4 with `Init` only: no Mathlib, no `sorry`, no `admit`, no `native_decide`, and no custom axioms. Every theorem is backed by a kernel axiom audit, a small executable witness, independent Python verification, and a reproducible technical whitepaper.

## Current Verified Resolutions

Current count: **41 verified resolutions** (1 disproved, 40 proved).

| Sequence | Verdict | Main theorem | Module |
| --- | --- | --- | --- |
| [A364906](https://oeis.org/A364906) | **Disproved** — minimal counterexample `n = 1547 = 7 * 13 * 17`, with an infinite family `91 * p_{2k+1}` | `OeisA364906.a364906_disproof` | [A364906.lean](OeisConjectures/A364906.lean) |
| [A362559](https://oeis.org/A362559) | **Proved** — weighted-sum reversal identity | `OeisA362559.a362559_conjecture` | [A362559.lean](OeisConjectures/A362559.lean) |
| [A386580](https://oeis.org/A386580) | **Proved** — distinct run-length permutations iff disjoint strict partitions | `OeisA386580.a386580_conjecture` | [A386580.lean](OeisConjectures/A386580.lean) |
| [A138904](https://oeis.org/A138904) | **Proved** — binary rotational symmetry counts are exactly divisors of `n` | `OeisA138904.a138904_conjecture` | [A138904.lean](OeisConjectures/A138904.lean) |
| [A368633](https://oeis.org/A368633) | **Proved** — odd coefficients exactly at degrees `2^k - 1` | `OeisA368633.a368633_conjecture` | [A368633.lean](OeisConjectures/A368633.lean) |
| [A380710](https://oeis.org/A380710) | **Proved** — odd coefficients exactly at `0` and powers of two | `OeisA380710.a380710_conjecture` | [A380710.lean](OeisConjectures/A380710.lean) |
| [A326816](https://oeis.org/A326816) | **Proved** — bitwise-AND recurrence is odd iff `n` is a power of two | `OeisA326816.a326816_conjecture` | [A326816.lean](OeisConjectures/A326816.lean) |
| [A368634](https://oeis.org/A368634) | **Proved** — odd coefficients exactly at degrees `2^k - 1` | `OeisA368634.a368634_conjecture` | [A368634.lean](OeisConjectures/A368634.lean) |
| [A368635](https://oeis.org/A368635) | **Proved** — odd coefficients exactly at degrees `2^k - 1` | `OeisA368635.a368635_conjecture` | [A368635.lean](OeisConjectures/A368635.lean) |
| [A368629](https://oeis.org/A368629) | **Proved** — odd coefficients exactly at degrees `2^k - 1` | `OeisA368629.a368629_conjecture` | [A368629.lean](OeisConjectures/A368629.lean) |
| [A368628](https://oeis.org/A368628) | **Proved** — odd coefficients exactly at degrees `(4^k - 1) / 3` | `OeisA368628.a368628_conjecture` | [A368628.lean](OeisConjectures/A368628.lean) |
| [A368626](https://oeis.org/A368626) | **Proved** — odd coefficients exactly at degrees `2^k - 1` | `OeisA368626.a368626_conjecture` | [A368626.lean](OeisConjectures/A368626.lean) |
| [A368593](https://oeis.org/A368593) | **Proved** — odd coefficients exactly at degrees `2^k - 1` | `OeisA368593.a368593_conjecture` | [A368593.lean](OeisConjectures/A368593.lean) |
| [A397588](https://oeis.org/A397588) | **Proved** — odd terms exactly at powers of two | `OeisA397588.a397588_conjecture` | [A397588.lean](OeisConjectures/A397588.lean) |
| [A375439](https://oeis.org/A375439) | **Proved** — odd terms exactly at `3^k` and `2*3^k` | `OeisA375439.a375439_conjecture` | [A375439.lean](OeisConjectures/A375439.lean) |
| [A389540](https://oeis.org/A389540) | **Proved** - odd terms exactly at powers of two | `OeisA389540.a389540_conjecture` | [A389540.lean](OeisConjectures/A389540.lean) |
| [A389536](https://oeis.org/A389536) | **Proved** - `a(n) ≡ 2 (mod 4)` at `2^p+1`, else `0 (mod 4)` for `n>1` | `OeisA389536.a389536_conjecture` | [A389536.lean](OeisConjectures/A389536.lean) |
| [A389537](https://oeis.org/A389537) | **Proved** - `a(n) ≡ 2 (mod 4)` at `3*2^k`, else `0 (mod 4)` for `n>2` | `OeisA389537.a389537_conjecture` | [A389537.lean](OeisConjectures/A389537.lean) |
| [A389542](https://oeis.org/A389542) | **Proved** - `a(n) ≡ 2 (mod 4)` at `2^p+1`, else `0 (mod 4)` for `n>1` | `OeisA389542.a389542_conjecture` | [A389542.lean](OeisConjectures/A389542.lean) |
| [A393170](https://oeis.org/A393170) | **Proved** - `a(n)` is odd iff `n` is a power of two for `n>0` | `OeisA393170.a393170_conjecture` | [A393170.lean](OeisConjectures/A393170.lean) |
| [A393173](https://oeis.org/A393173) | **Proved** - `a(n)` is odd iff `n` is a power of two for `n>0` | `OeisA393173.a393173_conjecture` | [A393173.lean](OeisConjectures/A393173.lean) |
| [A393850](https://oeis.org/A393850) | **Proved** - `a(n)` is odd iff `n` is a power of two for `n>0` | `OeisA393850.a393850_conjecture` | [A393850.lean](OeisConjectures/A393850.lean) |
| [A393856](https://oeis.org/A393856) | **Proved** - `a(n)` is odd iff `n` is a power of two for `n>0` | `OeisA393856.a393856_conjecture` | [A393856.lean](OeisConjectures/A393856.lean) |
| [A393857](https://oeis.org/A393857) | **Proved** - `a(n) ≡ 1 (mod 6)` for `n>=1` | `OeisA393857.a393857_conjecture` | [A393857.lean](OeisConjectures/A393857.lean) |
| [A393858](https://oeis.org/A393858) | **Proved** - `a(n)` is odd iff `n` is a power of two for `n>0` | `OeisA393858.a393858_conjecture` | [A393858.lean](OeisConjectures/A393858.lean) |
| [A393859](https://oeis.org/A393859) | **Proved** - `a(n) ≡ 1 (mod 8)` for `n>=1` | `OeisA393859.a393859_conjecture` | [A393859.lean](OeisConjectures/A393859.lean) |
| [A393867](https://oeis.org/A393867) | **Proved** - `a(n)` is odd for `n>=1` | `OeisA393867.a393867_conjecture` | [A393867.lean](OeisConjectures/A393867.lean) |
| [A392208](https://oeis.org/A392208) | **Proved** - `a(n)` is even iff `3|n` for `n>=1` | `OeisA392208.a392208_conjecture` | [A392208.lean](OeisConjectures/A392208.lean) |
| [A392525](https://oeis.org/A392525) | **Proved** - `a(n)` is odd iff `n` is a power of two | `OeisA392525.a392525_conjecture` | [A392525.lean](OeisConjectures/A392525.lean) |
| [A177775](https://oeis.org/A177775) | **Proved** - `a(n)` is odd iff `n` is a power of two | `OeisA177775.a177775_conjecture` | [A177775.lean](OeisConjectures/A177775.lean) |
| [A396093](https://oeis.org/A396093) | **Proved** - `a(2n)` even; `a(2n-1)` even iff `5|(2n-1)` | `OeisA396093.a396093_even_even_indices` | [A396093.lean](OeisConjectures/A396093.lean) |
| [A396099](https://oeis.org/A396099) | **Proved** - all terms are odd | `OeisA396099.a396099_conjecture` | [A396099.lean](OeisConjectures/A396099.lean) |
| [A396102](https://oeis.org/A396102) | **Proved** - `a(n) ≡ 1 (mod 3)` for `n>=1` | `OeisA396102.a396102_conjecture` | [A396102.lean](OeisConjectures/A396102.lean) |
| [A229044](https://oeis.org/A229044) | **Proved** - `a(n)` is odd iff `n+1` is a power of two | `OeisA229044.a229044_conjecture` | [A229044.lean](OeisConjectures/A229044.lean) |
| [A397241](https://oeis.org/A397241) | **Proved** - all terms are odd | `OeisA397241.a397241_conjecture` | [A397241.lean](OeisConjectures/A397241.lean) |
| [A397242](https://oeis.org/A397242) | **Proved** - `a(n)` is odd iff `n+1` is a power of two | `OeisA397242.a397242_conjecture` | [A397242.lean](OeisConjectures/A397242.lean) |
| [A397244](https://oeis.org/A397244) | **Proved** - `a(n)` is odd iff `n = 2*m+1` for some fibbinary `m` | `OeisA397244.a397244_conjecture` | [A397244.lean](OeisConjectures/A397244.lean) |
| [A397345](https://oeis.org/A397345) | **Proved** - `a(n)` is odd iff `n+1` is a power of two | `OeisA397345.a397345_conjecture` | [A397345.lean](OeisConjectures/A397345.lean) |
| [A397348](https://oeis.org/A397348) | **Proved** - `a(n)` is odd iff `n+1` is a power of two | `OeisA397348.a397348_conjecture` | [A397348.lean](OeisConjectures/A397348.lean) |
| [A397349](https://oeis.org/A397349) | **Proved** - `a(n)` is odd iff `n` is a power of two for `n>0` | `OeisA397349.a397349_conjecture` | [A397349.lean](OeisConjectures/A397349.lean) |
| [A397356](https://oeis.org/A397356) | **Proved** - `a(n)` is odd iff `n+1` is a power of two | `OeisA397356.a397356_conjecture` | [A397356.lean](OeisConjectures/A397356.lean) |

## Build and Verify

Prerequisites: [Lean 4 / elan](https://leanprover.github.io/lean4/doc/setup.html) for the Lean toolchain, and Python 3 for the independent verification script. The whitepaper build additionally uses the packages in [`paper/requirements.txt`](paper/requirements.txt).

Run all checks from the repository root:

```sh
lake build
lake env lean scripts/AxiomAudit.lean
lake exe oeis
python3 scripts/verify_all.py
```

To rebuild the technical whitepaper:

```sh
python3 -m pip install -r paper/requirements.txt
python3 paper/build_whitepaper.py --check
```

## Axiom Report

The Lean kernel axiom audit (`scripts/AxiomAudit.lean`) reports dependencies for the main theorems:

- `OeisA364906.counterexample_1547_eq`, `counterexample_1547_factors`, `a364906_1547_gcd_collision`: **empty axiom report**.
- `OeisA364906.a364906_disproof`, `OeisA364906.infinite_family_gcd_collision`, `OeisA362559.wsum_add_reverse`, `OeisA362559.a362559_conjecture`, `OeisA368628.a368628_conjecture`: `[propext, Quot.sound]`.
- `OeisA364906.a364906_1547_unique`, `OeisA364906.infinite_family_unique`, `OeisA386580.a386580_conjecture`, `OeisA138904.a138904_conjecture`, `OeisA368633.a368633_conjecture`, `OeisA380710.a380710_conjecture`, `OeisA326816.a326816_conjecture`, `OeisA368634.a368634_conjecture`, `OeisA368635.a368635_conjecture`, `OeisA368629.a368629_conjecture`, `OeisA368626.a368626_conjecture`, `OeisA368593.a368593_conjecture`, `OeisA397588.a397588_conjecture`, `OeisA375439.a375439_conjecture`, `OeisA389540.a389540_conjecture`, `OeisA389536.a389536_conjecture`, `OeisA389542.a389542_conjecture`, `OeisA393170.a393170_conjecture`, `OeisA393173.a393173_conjecture`, `OeisA393850.a393850_conjecture`, `OeisA393856.a393856_conjecture`, `OeisA393857.a393857_conjecture`, `OeisA393858.a393858_conjecture`, `OeisA393859.a393859_conjecture`, `OeisA393867.a393867_conjecture`, `OeisA392208.a392208_conjecture`, `OeisA392525.a392525_conjecture`, `OeisA177775.a177775_conjecture`, `OeisA396093.a396093_even_even_indices`, `OeisA396093.a396093_odd_index`, `OeisA396099.a396099_conjecture`, `OeisA396102.a396102_conjecture`, `OeisA229044.a229044_conjecture`, `OeisA397241.a397241_conjecture`, `OeisA397242.a397242_conjecture`, `OeisA397244.a397244_conjecture`, `OeisA397345.a397345_conjecture`, `OeisA397348.a397348_conjecture`, `OeisA397349.a397349_conjecture`, `OeisA397356.a397356_conjecture`: `[propext, Classical.choice, Quot.sound]`.

These are standard Lean axioms. There are no `sorryAx` dependencies and no custom axioms.

## Repository Layout

```text
.
├── OeisConjectures/          # One standalone Lean module per resolved sequence
├── OeisConjectures.lean      # Public Lean entry point importing all modules
├── Main.lean                 # Small executable witness (`lake exe oeis`)
├── scripts/
│   ├── AxiomAudit.lean       # Kernel axiom audit via `#print axioms`
│   └── verify_all.py         # Independent Python checks and Lean hygiene checks
├── docs/SCOPE.md             # Formalized statement scope for each resolution
├── paper/                    # Whitepaper source and generated PDF
├── .github/workflows/lean.yml
├── lakefile.toml
└── lean-toolchain
```

## Scope and Honesty

- **Lean proofs are the result.** The formal theorems in `OeisConjectures/` are the machine-checked claims.
- **Python checks are evidence.** `scripts/verify_all.py` independently re-computes finite data, checks initial terms, and enforces basic Lean hygiene. Finite checks are useful evidence, not a substitute for proof.
- **Out of scope: A091713.** A091713 was inspected and intentionally skipped because its gap is not formalized in the form needed for this repository's short, exact proof style.
- **No exaggerated claims.** Each module states the exact formalized theorem. If a sequence has a derived parity recurrence in Lean, the module documents how that recurrence follows from the OEIS generating-function definition.

## Technical Report

- [Whitepaper PDF](paper/oeis_conjectures_whitepaper.pdf)
- [Formal scope notes](docs/SCOPE.md)

## License

[MIT](LICENSE)

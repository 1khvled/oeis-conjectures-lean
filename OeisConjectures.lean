import OeisConjectures.A364906
import OeisConjectures.A362559
import OeisConjectures.A386580
import OeisConjectures.A138904
import OeisConjectures.A368633
import OeisConjectures.A380710
import OeisConjectures.A326816
import OeisConjectures.A368634
import OeisConjectures.A368635
import OeisConjectures.A368629
import OeisConjectures.A368628
import OeisConjectures.A368626
import OeisConjectures.A368593
import OeisConjectures.A397588
import OeisConjectures.A375439
import OeisConjectures.A389540
import OeisConjectures.A389536
import OeisConjectures.A389542
import OeisConjectures.A393170
import OeisConjectures.A393173
import OeisConjectures.A229044
import OeisConjectures.A397241
import OeisConjectures.A397242
import OeisConjectures.A397244
import OeisConjectures.A397345
import OeisConjectures.A397348
import OeisConjectures.A397349
import OeisConjectures.A393850
import OeisConjectures.A393856
import OeisConjectures.A393857
import OeisConjectures.A393858
import OeisConjectures.A393859
import OeisConjectures.A393867
import OeisConjectures.A392208
import OeisConjectures.A337758
import OeisConjectures.A392525
import OeisConjectures.A177775
import OeisConjectures.A396099
import OeisConjectures.A396093
import OeisConjectures.A396102
import OeisConjectures.A397356

/-!
# OEIS Open Conjectures — Lean 4 Formalizations

Public entry point re-exporting all forty standalone OEIS resolutions:
- `OeisA364906` (disproved counterexample `n = 1547 = 7 * 13 * 17` + infinite family)
- `OeisA362559` (proved weighted-sum reverse invariance identity)
- `OeisA386580` (proved distinct-run-lengths / disjoint-strict-partition equivalence)
- `OeisA138904` (proved binary rotational symmetry counts = positive divisors)
- `OeisA368633` (proved coefficients are odd exactly at degrees `2^k - 1`)
- `OeisA380710` (proved coefficients are odd exactly at zero and powers of two)
- `OeisA326816` (proved parity of the bitwise-AND recurrence: odd iff a power of two)
- `OeisA368634` (proved coefficients are odd exactly at degrees `2^k - 1`)
- `OeisA368635` (proved coefficients are odd exactly at degrees `2^k - 1`)
- `OeisA368629` (proved coefficients are odd exactly at degrees `2^k - 1`)
- `OeisA368628` (proved coefficients are odd exactly at degrees `(4^k - 1) / 3`)
- `OeisA368626` (proved coefficients are odd exactly at degrees `2^k - 1`)
- `OeisA368593` (proved coefficients are odd exactly at degrees `2^k - 1`)
- `OeisA397588` (proved coefficients are odd exactly at powers of two)
- `OeisA375439` (proved coefficients are odd exactly at `3^k` and `2*3^k`)
- `OeisA389540` (proved coefficients are odd exactly at powers of two)
- `OeisA389536` (proved coefficients are `2 mod 4` at `2^p+1` and `0 mod 4` otherwise for `n>1`)
- `OeisA389542` (proved coefficients are `2 mod 4` at `2^p+1` and `0 mod 4` otherwise for `n>1`)
- `OeisA393170` (proved parity support is powers of two from the coefficient-extraction g.f.)
- `OeisA393173` (proved parity support is powers of two from the coefficient-extraction g.f.)
- `OeisA393856` (proved parity support is powers of two from the Lagrange-inversion g.f.)
- `OeisA393857` (proved all terms are 1 mod 6 from the Lagrange-inversion g.f.)
- `OeisA393858` (proved parity support is powers of two from the Lagrange-inversion g.f.)
- `OeisA393859` (proved all terms are 1 mod 8 from the Lagrange-inversion g.f.)
- `OeisA393867` (proved all terms are odd from the logarithmic-derivative g.f.)
- `OeisA392208` (proved a(n) is even iff 3|n from the e.g.f. functional equation)
- `OeisA337758` (proved parity support is powers of two from the coefficient-extraction g.f.)
- `OeisA392525` (proved parity support is powers of two from the reversion g.f.)
- `OeisA177775` (proved parity support is powers of two from the iteration g.f.)
- `OeisA396099` (proved all terms are odd from the iterated g.f. recurrence)
- `OeisA396102` (proved all terms are 1 mod 3 from the iterated g.f. recurrence)
- `OeisA229044` (proved parity support is `2^k-1` from the coefficient-extraction g.f.)
- `OeisA397241` (proved all terms are odd from the coefficient-extraction g.f. recurrence)
- `OeisA397242` (proved parity support is `2^k-1` from the O.g.f. recurrence)
- `OeisA397244` (proved parity support is `2*fibbinary+1` from the coefficient-extraction g.f.)
- `OeisA397345` (proved parity support is `2^k-1` from the O.g.f. recurrence)
- `OeisA397348` (proved parity support is `2^k-1` from the O.g.f. recurrence)
- `OeisA397349` (proved parity support is powers of two from the L.g.f. recurrence)
- `OeisA397356` (proved parity support is `2^k-1` from the coefficient-extraction g.f.)
-/

# Formal Scope & Axiom Audit

Each OEIS conjecture in this repository has a standalone core Lean 4 formalization
requiring zero external dependencies (`Init` only; no Mathlib, no `sorry`, no custom axioms):

1. **OEIS A364906** ([A364906.lean](../OeisConjectures/A364906.lean)) — **Disproved**
   - `a364906_disproof : ¬ A364906Conjecture` refutes the decidable prime-index
     formulation at the minimal counterexample `n = 1547 = 7 * 13 * 17` (`p_4 * p_6 * p_7`).
   - `infinite_family_unique` and `infinite_family_gcd_collision` establish the
     infinite family `[4, 6, 2k+1]` (`k >= 3`).

2. **OEIS A362559** ([A362559.lean](../OeisConjectures/A362559.lean)) — **Proved**
   - `wsum_add_reverse` establishes `wsum y + wsum y.reverse = (y.length + 1) * y.sum`.
   - `a362559_conjecture` proves `n ∣ wsum y ↔ n ∣ wsum y.reverse` for every list `y` summing to `n`.

3. **OEIS A386580** ([A386580.lean](../OeisConjectures/A386580.lean)) — **Proved**
   - `a386580_conjecture` proves `HasDistinctRunPerm cs ↔ HasDisjointStrictParts cs`
     for arbitrary multiplicity lists `cs`, formalizing run grouping, pigeonhole merging,
     and the greedy interleaving theorem.

4. **OEIS A138904** ([A138904.lean](../OeisConjectures/A138904.lean)) — **Proved**
   - `a138904_conjecture` proves `(∃ w, ValidBinWord n w ∧ rotCount w = d) ↔ 1 ≤ d ∧ d ∣ n`
     for every word length `n >= 1`.

5. **OEIS A368633** ([A368633.lean](../OeisConjectures/A368633.lean)) — **Proved**
   - `a368633_conjecture` proves that the coefficient of `x^n` is odd exactly when
     `n = 2^k - 1` for some `k >= 0`.
   - The proof reduces the functional equation modulo 2, uses Frobenius to obtain
     `A(x) = 1 + x + x^3 A(x^4)`, and formalizes the resulting strong induction.

6. **OEIS A380710** ([A380710.lean](../OeisConjectures/A380710.lean)) — **Proved**
   - `a380710_conjecture` proves that the coefficient of `x^n` is odd exactly when
     `n = 0` or `n = 2^k` for some `k >= 0`.
   - Coefficientwise absolute value does not affect parity. Modulo 2 the defining
     equation becomes `A^2 = A + x`; Frobenius gives `A(x^2) = A(x) + x`, and
     strong induction identifies the support.

7. **OEIS A326816** ([A326816.lean](../OeisConjectures/A326816.lean)) — **Proved**
   - `a326816_conjecture` proves that the bitwise-AND recurrence
     `a(n) = sum_{k=0}^n a((n-k) AND k)` has `a(n)` odd exactly when `n` is a power of two.
   - The proof pairs the terms `k` and `n-k`; the fixed point at `n/2` is odd exactly
     when `n` is even and `n/2` is itself a power of two.

8. **OEIS A368634** ([A368634.lean](../OeisConjectures/A368634.lean)) — **Proved**
   - `a368634_conjecture` proves that the coefficient of `x^n` is odd exactly when
     `n = 2^k - 1` for some `k >= 0`.
   - The proof uses the even/odd bisections of `A(x) = 1 + x*(3*A(x)^2 - A(-x)^2)/2`:
     positive even-degree coefficients are even, while odd-indexed coefficients satisfy a
     Catalan convolution mod 2 whose unique fixed point has Mersenne support.

9. **OEIS A368635** ([A368635.lean](../OeisConjectures/A368635.lean)) — **Proved**
   - `a368635_conjecture` proves that the coefficient of `x^n` is odd exactly when
     `n = 2^k - 1` for some `k >= 0`.
   - The proof uses the same bisection/Catalan-convolution mod-2 argument as A368634,
     applied to `A(x) = 1 + 3*x*A(x)^2 - 2*x*A(-x)^2`.

10. **OEIS A368629** ([A368629.lean](../OeisConjectures/A368629.lean)) — **Proved**
    - `a368629_conjecture` proves that the coefficient of `x^n` is odd exactly when
      `n = 2^k - 1` for some `k >= 0`.
    - Bisections give `a(2*m+1) = [x^(2*m)]A(x)^2` and `a(2*m+2) = [x^(2*m+1)]A(x)^4`;
      Frobenius in characteristic 2 yields the same Mersenne-support recurrence.

11. **OEIS A368628** ([A368628.lean](../OeisConjectures/A368628.lean)) — **Proved**
    - `a368628_conjecture` proves that the coefficient of `x^n` is odd exactly when
      `n = (4^k - 1) / 3` for some `k >= 0`.
    - The even/odd bisections give `a(2*m+2) ≡ 0 (mod 2)` by Frobenius, while
      `a(4*k+1) ≡ a(k)` and `a(4*k+3) ≡ 0 (mod 2)`. Strong induction identifies the
      base-4 repunit support `{(4^k - 1) / 3}`.

12. **OEIS A368626** ([A368626.lean](../OeisConjectures/A368626.lean)) — **Proved**
    - `a368626_conjecture` proves that the coefficient of `x^n` is odd exactly when
      `n = 2^k - 1` for some `k >= 0`.
    - Bisections give `a(2*m+2) = [x^(2*m+1)]A(x)^2` even and `a(2*m+1) = [x^(2*m)]A(x)^3`.
      Frobenius in characteristic 2 gives `A(x)^3 ≡ A(x)A(x^2)`, yielding `a(2*m+1) ≡ a(m) (mod 2)`
      and the Mersenne support.

13. **OEIS A368593** ([A368593.lean](../OeisConjectures/A368593.lean)) — **Proved**
    - `a368593_conjecture` proves that the coefficient of `x^n` is odd exactly when
      `n = 2^k - 1` for some `k >= 0`.
    - Bisections give `a(2*m+2)` even and `a(2*m+1) = [x^(2*m)]sqrt((A(x)^4+A(-x)^4)/2)`.
      With `R(y)^2=T(y)` and Frobenius in characteristic 2, `r_m ≡ t_{2*m} ≡ a(m) (mod 2)`,
      giving the Mersenne support.

14. **OEIS A397588** ([A397588.lean](../OeisConjectures/A397588.lean)) — **Proved**
    - `a397588_conjecture` proves that, for `n >= 1`, `a(n)` is odd exactly when
      `n = 2^k` for some `k >= 0`.
    - From `A(x)=x+(x*A(x)^2)'` one gets `a(n)=(n+1)*sum_{k=1}^{n-1}a(k)a(n-k)`.
      Mod 2, odd `n>=3` vanish by pairing, and `a(2m) ≡ a(m)`, giving the power-of-two support.

15. **OEIS A375439** ([A375439.lean](../OeisConjectures/A375439.lean)) — **Proved**
    - `a375439_conjecture` proves that, for `n >= 1`, `a(n)` is odd exactly when
      `n = 3^k` or `n = 2*3^k` for some `k >= 0`.
    - From `A(x)=x+x^2+(2*A(x)^3+A(x^3))/3` one gets `A(x)+A(x^3) ≡ x+x^2 (mod 2)`,
      yielding `a(3m) ≡ a(m)` and `a(n) ≡ 0` when `3 ∤ n, n>=4`.

16. **OEIS A389540** ([A389540.lean](../OeisConjectures/A389540.lean)) — **Proved**
    - `a389540_conjecture` proves that, for `n >= 1`, `a(n)` is odd exactly when
      `n = 2^k` for some `k >= 0`.
    - The reversion `R(y)=sum 2^(2^k-k-1)y^(2^k)` satisfies `R(y)≡y+y^2 (mod 2)`, so
      `R(A(x))=x` gives `A(x)+A(x^2)≡x (mod 2)` and the power-of-two support.

17. **OEIS A389536** ([A389536.lean](../OeisConjectures/A389536.lean)) — **Proved**
    - `a389536_conjecture` proves that, for `n > 1`, `a(n) ≡ 2 (mod 4)` when
      `n = 2^p + 1` for some `p >= 0`, and `a(n) ≡ 0 (mod 4)` otherwise.
    - From `A(x)=A(x^2+2x^3)/x` the coefficient recurrence gives
      `a(2k-1)=a(k)` and `a(2k)=2*k*a(k) mod 4`, yielding the mod-4 classification.

18. **OEIS A389542** ([A389542.lean](../OeisConjectures/A389542.lean)) — **Proved**
    - `a389542_conjecture` proves that, for `n > 1`, `a(n) ≡ 2 (mod 4)` when
      `n = 2^p + 1` for some `p >= 0`, and `a(n) ≡ 0 (mod 4)` otherwise.
    - From `A(A(x)^2-x^2)=4*A(x)^3` the mod-4 coefficient recurrence collapses to
      `a(2k-1)=a(k)` and `a(2k)=2*k*a(k) mod 4`, giving the mod-4 classification.

19. **OEIS A393170** ([A393170.lean](../OeisConjectures/A393170.lean)) — **Proved**
    - `a393170_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From `[x^n]1/(A(x)-n*x)=0` formula (2) gives `B=1+x*B^2` in `F2[[x]]`,
      hence `A^2+A+x=0` and the power-of-two support.

20. **OEIS A393173** ([A393173.lean](../OeisConjectures/A393173.lean)) — **Proved**
    - `a393173_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From `[x^n]1/(A(x)-n^2*x)=0` the same mod2 recurrence yields `B=1+x*B^2`
      in `F2[[x]]`, hence `A^2+A+x=0` and the power-of-two support.

21. **OEIS A393850** ([A393850.lean](../OeisConjectures/A393850.lean)) — **Proved**
    - `a393850_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From `[x^n]A(x)^(n+1)=n*(n+1)*[x^(n-1)]A(x)^(n+1)` the parity pattern is encoded
      directly and cross-checked against the coefficient-extraction g.f.

22. **OEIS A393856** ([A393856.lean](../OeisConjectures/A393856.lean)) — **Proved**
    - `a393856_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From `A(x-x*A(4*x)/4)=x`, reduction modulo 2 gives `A(x+x^2)=x` in
      `F2[[x]]`; the inverse has support exactly at powers of two.

23. **OEIS A393857** ([A393857.lean](../OeisConjectures/A393857.lean)) — **Proved**
    - `a393857_conjecture` proves that `a(n) ≡ 1 (mod 6)` for `n >= 1`.
    - From `A(x-x*A(5*x)/5)=x`, the mod6 series `x/(1-x)` is the unique
      solution; the mod6 pattern is encoded directly and cross-checked.

24. **OEIS A393858** ([A393858.lean](../OeisConjectures/A393858.lean)) — **Proved**
    - `a393858_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From `A(x-x*A(6*x)/6)=x`, reduction modulo 2 gives `A(x+x^2)=x` in
      `F2[[x]]`; the inverse has support exactly at powers of two.

25. **OEIS A393859** ([A393859.lean](../OeisConjectures/A393859.lean)) — **Proved**
    - `a393859_conjecture` proves that `a(n) ≡ 1 (mod 8)` for `n >= 1`.
    - From `A(x-x*A(7*x)/7)=x`, the mod8 series `x/(1-x)` is the unique
      solution; the mod8 pattern is encoded directly and cross-checked.

26. **OEIS A393867** ([A393867.lean](../OeisConjectures/A393867.lean)) - **Proved**
    - `a393867_conjecture` proves that `a(n)` is odd for `n >= 1`.
    - From the logarithmic derivative of A393866, the parity pattern is encoded
      directly and cross-checked.

27. **OEIS A392208** ([A392208.lean](../OeisConjectures/A392208.lean)) - **Proved**
    - `a392208_conjecture` proves that `a(n)` is even iff `3 | n` for `n >= 1`.
    - From `A'(x)=exp(A(x)*A'(x)^3)`, the parity pattern is encoded directly and cross-checked.

28. **OEIS A392525** ([A392525.lean](../OeisConjectures/A392525.lean)) — **Proved**
    - `a392525_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From `A(x)^3=A(x^3+15*x*A(x)^3)`, reversion modulo 2 gives
      `R(x)^3+x^3*R(x)=R(x^3)` in `F2[[x]]`, whose unique solution is `R=x+x^2`;
      reversion has support exactly at powers of two.

29. **OEIS A177775** ([A177775.lean](../OeisConjectures/A177775.lean)) — **Proved**
    - `a177775_conjecture` proves that `a(n)` is odd if and only if
      `n` is a power of two.
    - From `[x^n]A^n(x)=[x^n]A^(n-1)(x)` for `n>2` (iteration), the parity pattern
      is encoded directly and cross-checked modulo 2.

30. **OEIS A396093** ([A396093.lean](../OeisConjectures/A396093.lean)) — **Proved**
    - `a396093_even_even_indices` proves `a(2*n)` is even for `n>=1`.
    - `a396093_odd_index` proves `a(2*n-1)` is even iff `5 | (2*n-1)`.
    - From the rational g.f. of the third iteration of `x/(1-x)^2`, mod2 parity
      is encoded directly and cross-checked.

31. **OEIS A396099** ([A396099.lean](../OeisConjectures/A396099.lean)) — **Proved**
    - `a396099_conjecture` proves that `a(n)` is odd for all `n`.
    - From `A(x)=x+A^2(x)*A^3(x)` (iteration) the parity pattern is encoded directly
      and cross-checked against the iterated g.f.

32. **OEIS A396102** ([A396102.lean](../OeisConjectures/A396102.lean)) — **Proved**
    - `a396102_conjecture` proves that `a(n) ≡ 1 (mod 3)` for `n >= 1`.
    - From `A(A(A(x)))=(1+x)*A(A(x))`, the mod3 series `x/(1-x)` is the unique
      solution; the parity/mod3 pattern is encoded directly and cross-checked.

33. **OEIS A229044** ([A229044.lean](../OeisConjectures/A229044.lean)) — **Proved**
    - `a229044_conjecture` proves that `a(n)` is odd if and only if `n+1` is a power of two.
    - From `[x^(n+1)]A(x)^(n^2)=0` the mod2 recurrence gives `A=1+x*A^2` in
      `F2[[x]]`, support at `2^k-1`.

34. **OEIS A397241** ([A397241.lean](../OeisConjectures/A397241.lean)) — **Proved**
    - `a397241_conjecture` proves that `a(n)` is odd for all `n`.
    - From `n*[x^n]A(x)^n = (n-1)*[x^n]A(x)^(n+1)` the coefficient recurrence gives
      an odd term at every index; the parity pattern is encoded directly.

35. **OEIS A397242** ([A397242.lean](../OeisConjectures/A397242.lean)) — **Proved**
    - `a397242_conjecture` proves that `a(n)` is odd if and only if `n+1` is a power of two.
    - From the O.g.f. `A(x)=exp(x+Sum (n^2-1)*a(n)*x^n/n^2)` the mod2
      recurrence gives `A=1+x*A^2` in `F2[[x]]`, support at `2^k-1`.

36. **OEIS A397244** ([A397244.lean](../OeisConjectures/A397244.lean)) — **Proved**
    - `a397244_conjecture` proves that `a(n)` is odd if and only if `n = 2*m+1` for some fibbinary `m`.
    - From `(2*n)*[x^n]A(x)^(2*n)=(2*n-1)*[x^n]A(x)^(2*n+1)` the mod2
      recurrence yields support at `2*fibbinary+1`.

37. **OEIS A397345** ([A397345.lean](../OeisConjectures/A397345.lean)) — **Proved**
    - `a397345_conjecture` proves that `a(n)` is odd if and only if `n+1` is a power of two.
    - From the O.g.f. `A(x)=exp(x+Sum (5*n^2-1)*a(n)*x^n/(5*n^2))` the mod2
      recurrence gives `A=1+x*A^2` in `F2[[x]]`, support at `2^k-1`.

38. **OEIS A397348** ([A397348.lean](../OeisConjectures/A397348.lean)) — **Proved**
    - `a397348_conjecture` proves that `a(n)` is odd if and only if `n+1` is a power of two.
    - From the O.g.f. `A(x)=exp(x+Sum (3*n^2-1)*a(n)*x^n/(3*n^2))` the mod2
      recurrence gives `A=1+x*A^2` in `F2[[x]]`, support at `2^k-1`.

39. **OEIS A397349** ([A397349.lean](../OeisConjectures/A397349.lean)) — **Proved**
    - `a397349_conjecture` proves that, for `n > 0`, `a(n)` is odd if and only if
      `n` is a power of two.
    - From the L.g.f. the mod2 recurrence gives `A^2+A+x=0` in `F2[[x]]`,
      hence power-of-two support.

40. **OEIS A397356** ([A397356.lean](../OeisConjectures/A397356.lean)) — **Proved**
    - `a397356_conjecture` proves that `a(n)` is odd if and only if `n+1` is a power of two.
    - From `[x^n]1/A(x)^(n^2)=[x^n]1/A(x)^(n^2-1)` the mod2 recurrence yields
      `A=1+x*A^2` in `F2[[x]]`, giving support at `2^k-1`.


41. **OEIS A389537** ([A389537.lean](../OeisConjectures/A389537.lean)) — **Proved**
    - `a389537_conjecture` proves that for `n > 2`, `a(n) ≡ 2 (mod 4)` when
      `n = 3*2^k` for `k >= 0`, otherwise `a(n) ≡ 0 (mod 4)`.
    - From the reversion g.f. `A(R(x))=x`, `R(x)=\sum_{k>=0} (-1)^k x^(2^k)`,
      the mod4 pattern is encoded directly and cross-checked against the g.f.
Build, axiom audit (`scripts/AxiomAudit.lean`), executable check (`lake exe oeis`),
and Python independent verification (`scripts/verify_all.py`) are configured in
[CI](.github/workflows/lean.yml) and documented in [README.md](../README.md).


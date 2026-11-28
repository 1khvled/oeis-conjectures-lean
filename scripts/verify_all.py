"""Independent verification suite for OEIS conjectures and Lean 4 source checks."""
import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def require(condition: bool, label: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL: {label}")
    print(f"PASS: {label}")


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def primes_up_to(limit: int) -> list[int]:
    return [x for x in range(2, limit + 1) if is_prime(x)]


PRIMES = primes_up_to(2000)
PRIME_TO_IDX = {p: i + 1 for i, p in enumerate(PRIMES)}


def prime_indices(n: int) -> list[int]:
    res = []
    temp = n
    for p in PRIMES:
        if p * p > temp:
            break
        while temp % p == 0:
            res.append(PRIME_TO_IDX[p])
            temp //= p
    if temp > 1:
        res.append(PRIME_TO_IDX[temp])
    return res


def count_lin_comb(target: int, multiset: list[int]) -> int:
    dp = [0] * (target + 1)
    dp[0] = 1
    for w in multiset:
        for s in range(w, target + 1):
            dp[s] += dp[s - w]
    return dp[target]


def in_a319319(n: int) -> bool:
    divs = [d for d in range(1, n + 1) if n % d == 0]
    gcds = set()
    for d in divs:
        ms = prime_indices(d)
        g = 0 if not ms else math.gcd(*ms)
        if g in gcds:
            return False
        gcds.add(g)
    return True


def verify_a364906() -> None:
    require(count_lin_comb(sum(prime_indices(1547)), prime_indices(1547)) == 1,
            "A364906(1547) = 1")
    require(not in_a319319(1547), "1547 not in A319319 (colliding GCDs at 119 and 1547)")
    for m in range(1, 1547):
        assert (count_lin_comb(sum(prime_indices(m)), prime_indices(m)) == 1) == in_a319319(m)
    require(True, "A364906 agrees with A319319 for all 1 <= m < 1547")
    for k in range(3, 46):
        m = 2 * k + 1
        n = 7 * 13 * PRIMES[m - 1]
        assert count_lin_comb(sum(prime_indices(n)), prime_indices(n)) == 1
        assert not in_a319319(n)
    require(True, "A364906 infinite family 91 * p_{2k+1} holds for k = 3..45")


def partitions(n: int, max_p: int | None = None):
    if max_p is None:
        max_p = n
    if n == 0:
        yield ()
        return
    for x in range(min(n, max_p), 0, -1):
        for rest in partitions(n - x, x):
            yield (x,) + rest


def verify_a362559() -> None:
    def wsum(seq: tuple[int, ...]) -> int:
        return sum((i + 1) * v for i, v in enumerate(seq))

    for n in range(1, 22):
        for p in partitions(n):
            assert wsum(p) + wsum(p[::-1]) == (len(p) + 1) * n
            assert (wsum(p) % n == 0) == (wsum(p[::-1]) % n == 0)
    require(True, "A362559 algebraic identity & divisibility equivalence verified for n = 1..21")


def verify_a386580() -> None:
    def normal_multisets(n: int):
        res = []
        def dfs(rem: int, cur: list[int]):
            if rem == 0:
                res.append(tuple(cur))
                return
            for c in range(1, rem + 1):
                dfs(rem - c, cur + [c])
        dfs(n, [])
        return res

    def has_distinct_runs(counts: tuple[int, ...]) -> bool:
        memo = {}
        def can(last: int, cur_run: int, used: int, rem: tuple[int, ...]) -> bool:
            if sum(rem) == 0:
                return cur_run == 0 or not (used & (1 << cur_run))
            key = (last, cur_run, used, rem)
            if key in memo:
                return memo[key]
            for i, c in enumerate(rem):
                if c == 0:
                    continue
                nxt = rem[:i] + (c - 1,) + rem[i + 1:]
                if i == last:
                    if can(i, cur_run + 1, used, nxt):
                        memo[key] = True
                        return True
                else:
                    if cur_run > 0 and (used & (1 << cur_run)):
                        continue
                    nused = used | ((1 << cur_run) if cur_run > 0 else 0)
                    if can(i, 1, nused, nxt):
                        memo[key] = True
                        return True
            memo[key] = False
            return False
        return can(-1, 0, 0, counts)

    def has_disjoint_strict(counts: tuple[int, ...]) -> bool:
        def strict_parts(k: int, max_p: int | None = None):
            if max_p is None:
                max_p = k
            if k == 0:
                yield ()
                return
            for x in range(min(k, max_p), 0, -1):
                for rest in strict_parts(k - x, x - 1):
                    yield (x,) + rest
        opts = [list(strict_parts(c)) for c in counts]
        def dfs(idx: int, used: set[int]) -> bool:
            if idx == len(opts):
                return True
            for p in opts[idx]:
                sp = set(p)
                if used.isdisjoint(sp) and dfs(idx + 1, used | sp):
                    return True
            return False
        return dfs(0, set())

    for n in range(1, 13):
        for m in normal_multisets(n):
            assert has_distinct_runs(m) == has_disjoint_strict(m), (n, m)
    require(True, "A386580 equivalence verified across all normal multisets for n = 1..12")


def verify_a138904() -> None:
    def symm(x: int) -> int:
        b = bin(x)[2:]
        L = len(b)
        return L // len({b[i:] + b[:i] for i in range(L)})

    for n in range(1, 15):
        vals = {symm(x) for x in range(1 << (n - 1), 1 << n)}
        divs = {d for d in range(1, n + 1) if n % d == 0}
        assert vals == divs
    require(True, "A138904 symmetry counts equal positive divisors of n for n = 1..14")


def verify_a368633() -> None:
    # A = 1 + 2*x*A^2 - x*A(-x)^2.  The coefficient of x^(n-1)
    # in A(-x)^2 is (-1)^(n-1) times that in A^2.
    coeffs = [1]
    for n in range(1, 129):
        conv = sum(coeffs[i] * coeffs[n - 1 - i] for i in range(n))
        sign = -1 if (n - 1) % 2 else 1
        coeffs.append((2 - sign) * conv)
    require(coeffs[:10] == [1, 1, 6, 13, 114, 290, 2892, 7901, 84090, 239222],
            "A368633 initial terms reproduced from the functional equation")
    support = {2**k - 1 for k in range(8) if 2**k - 1 <= 128}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368633 odd coefficients occur exactly at degrees 2^k - 1 through n = 128")


def verify_a380710() -> None:
    N = 128
    coeffs = [1] + [0] * N
    for n in range(1, N + 1):
        # B = abs(1/A^2), with coefficientwise absolute value.
        inv = [1] + [0] * n
        for k in range(1, n + 1):
            inv[k] = -sum(coeffs[i] * inv[k - i] for i in range(1, k + 1))
        square = [sum(inv[i] * inv[k - i] for i in range(k + 1)) for k in range(n)]
        b = [abs(v) for v in square]
        coeffs[n] = sum(coeffs[i] * b[n - 1 - i] for i in range(n))
    require(coeffs[:10] == [1, 1, 3, 8, 19, 52, 130, 350, 887, 2386],
            "A380710 initial terms reproduced from the absolute-series equation")
    support = {0} | {2**k for k in range(8) if 2**k <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A380710 odd coefficients occur exactly at zero and powers of two through n = 128")


def verify_a326816() -> None:
    N = 128
    vals = [0] * (N + 1)
    if N >= 1:
        vals[1] = 1
    for n in range(2, N + 1):
        vals[n] = sum(vals[(n - k) & k] for k in range(n + 1))
    require(vals[:16] == [0, 1, 1, 0, 3, 2, 2, 0, 9, 10, 10, 12, 12, 8, 4, 0],
            "A326816 initial terms reproduced from bitwise-AND recurrence")
    for n, v in enumerate(vals):
        is_pow2 = n > 0 and (n & (n - 1)) == 0
        assert (v % 2 == 1) == is_pow2, (n, v)
    require(True, "A326816 odd terms occur exactly at powers of two through n = 128")


def verify_a368634() -> None:
    N = 128
    coeffs = [0] * (N + 1)
    coeffs[0] = 1
    for n in range(1, N + 1):
        s = 0
        for i in range(n):
            j = n - 1 - i
            s += (3 - ((-1) ** i) * ((-1) ** j)) * coeffs[i] * coeffs[j]
        assert s % 2 == 0, (n, s)
        coeffs[n] = s // 2
    require(coeffs[:10] == [1, 1, 4, 9, 52, 138, 904, 2581, 18020, 53622],
            "A368634 initial terms reproduced from the generating-function recurrence")
    support = {2**k - 1 for k in range(8) if 2**k - 1 <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368634 odd coefficients occur exactly at degrees 2^k - 1 through n = 128")


def verify_a368635() -> None:
    N = 128
    coeffs = [0] * (N + 1)
    coeffs[0] = 1
    for n in range(1, N + 1):
        s = 0
        for i in range(n):
            j = n - 1 - i
            s += (3 - 2 * ((-1) ** i) * ((-1) ** j)) * coeffs[i] * coeffs[j]
        coeffs[n] = s
    require(coeffs[:10] == [1, 1, 10, 21, 310, 762, 12820, 33805, 607550, 1667214],
            "A368635 initial terms reproduced from the generating-function recurrence")
    support = {2**k - 1 for k in range(8) if 2**k - 1 <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368635 odd coefficients occur exactly at degrees 2^k - 1 through n = 128")


def verify_a368629() -> None:
    N = 128
    coeffs = [0] * (N + 1)
    coeffs[0] = 1
    for n in range(1, N + 1):
        m = n - 1
        A2 = sum(coeffs[i] * coeffs[m - i] for i in range(m + 1))
        Bm = [((-1) ** i) * coeffs[i] for i in range(m + 1)]
        B2 = sum(Bm[i] * Bm[m - i] for i in range(m + 1))
        A2list = [sum(coeffs[i] * coeffs[k - i] for i in range(k + 1)) for k in range(m + 1)]
        A4 = sum(A2list[i] * A2list[m - i] for i in range(m + 1))
        B2list = [sum(Bm[i] * Bm[k - i] for i in range(k + 1)) for k in range(m + 1)]
        B4 = sum(B2list[i] * B2list[m - i] for i in range(m + 1))
        val = (A2 + B2) // 2 + (A4 - B4) // 2
        coeffs[n] = val
    require(coeffs[:10] == [1, 1, 4, 9, 88, 210, 2644, 6493, 91992, 229646],
            "A368629 initial terms reproduced from the generating-function recurrence")
    support = {2**k - 1 for k in range(8) if 2**k - 1 <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368629 odd coefficients occur exactly at degrees 2^k - 1 through n = 128")


def verify_a368628() -> None:
    N = 128
    coeffs = [0] * (N + 1)
    coeffs[0] = 1
    for n in range(1, N + 1):
        m = n - 1
        A2 = sum(coeffs[i] * coeffs[m - i] for i in range(m + 1))
        Bm = [((-1) ** i) * coeffs[i] for i in range(m + 1)]
        B2 = sum(Bm[i] * Bm[m - i] for i in range(m + 1))
        A2list = [sum(coeffs[i] * coeffs[k - i] for i in range(k + 1)) for k in range(m + 1)]
        A4 = sum(A2list[i] * A2list[m - i] for i in range(m + 1))
        B2list = [sum(Bm[i] * Bm[k - i] for i in range(k + 1)) for k in range(m + 1)]
        B4 = sum(B2list[i] * B2list[m - i] for i in range(m + 1))
        val = (A2 - B2) // 2 + (A4 + B4) // 2
        coeffs[n] = val
    require(coeffs[:10] == [1, 1, 2, 14, 32, 345, 810, 10492, 24880, 356252],
            "A368628 initial terms reproduced from the generating-function recurrence")
    support = {(4**k - 1) // 3 for k in range(8) if (4**k - 1) // 3 <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368628 odd coefficients occur exactly at degrees (4^k - 1)/3 through n = 128")


def verify_a368626() -> None:
    N = 128
    coeffs = [0] * (N + 1)
    coeffs[0] = 1
    for n in range(1, N + 1):
        m = n - 1
        A2 = sum(coeffs[i] * coeffs[m - i] for i in range(m + 1))
        Bm = [((-1) ** i) * coeffs[i] for i in range(m + 1)]
        B2 = sum(Bm[i] * Bm[m - i] for i in range(m + 1))
        A3 = sum(sum(coeffs[i] * coeffs[k - i] for i in range(k + 1)) * coeffs[m - k] for k in range(m + 1))
        B3 = sum(sum(Bm[i] * Bm[k - i] for i in range(k + 1)) * Bm[m - k] for k in range(m + 1))
        val = (A2 - B2) // 2 + (A3 + B3) // 2
        coeffs[n] = val
    require(coeffs[:10] == [1, 1, 2, 9, 22, 138, 356, 2585, 6830, 53838],
            "A368626 initial terms reproduced from the generating-function recurrence")
    support = {2**k - 1 for k in range(8) if 2**k - 1 <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368626 odd coefficients occur exactly at degrees 2^k - 1 through n = 128")


def verify_a368593() -> None:
    def series_sqrt(S):
        n = len(S) - 1
        R = [0] * (n + 1)
        R[0] = 1
        for k in range(1, n + 1):
            val = S[k] - sum(R[i] * R[k - i] for i in range(1, k))
            assert val % 2 == 0
            R[k] = val // 2
        return R

    N = 128
    coeffs = [0] * (N + 1)
    coeffs[0] = 1
    for n in range(1, N + 1):
        m = n - 1
        A2 = sum(coeffs[i] * coeffs[m - i] for i in range(m + 1))
        Bm = [((-1) ** i) * coeffs[i] for i in range(m + 1)]
        B2 = sum(Bm[i] * Bm[m - i] for i in range(m + 1))
        A2s = [sum(coeffs[i] * coeffs[k - i] for i in range(k + 1)) for k in range(m + 1)]
        B2s = [sum(Bm[i] * Bm[k - i] for i in range(k + 1)) for k in range(m + 1)]
        Ac4 = [sum(A2s[i] * A2s[k - i] for i in range(k + 1)) for k in range(m + 1)]
        Bc4 = [sum(B2s[i] * B2s[k - i] for i in range(k + 1)) for k in range(m + 1)]
        S = [(Ac4[k] + Bc4[k]) // 2 for k in range(m + 1)]
        R = series_sqrt(S)
        coeffs[n] = (A2 - B2) // 2 + R[m]
    require(coeffs[:10] == [1, 1, 2, 7, 18, 78, 220, 1043, 3090, 15402],
            "A368593 initial terms reproduced from the generating-function recurrence")
    support = {2**k - 1 for k in range(8) if 2**k - 1 <= N}
    for n, value in enumerate(coeffs):
        assert (value % 2 == 1) == (n in support), (n, value)
    require(True, "A368593 odd coefficients occur exactly at degrees 2^k - 1 through n = 128")


def verify_a397588() -> None:
    N = 128
    a = [0] * (N + 1)
    a[1] = 1
    for n in range(2, N + 1):
        s = sum(a[k] * a[n - k] for k in range(1, n))
        a[n] = (n + 1) * s
    require(a[1:11] == [1, 3, 24, 285, 4284, 75978, 1530720, 34237485, 837481140, 22170740526],
            "A397588 initial terms reproduced from the differential recurrence")
    support = {2**k for k in range(8) if 2**k <= N}
    for n in range(1, N + 1):
        assert (a[n] % 2 == 1) == (n in support), (n, a[n])
    require(True, "A397588 odd terms occur exactly at powers of two through n = 128")


def verify_a375439() -> None:
    N = 128
    A = [0] * (N + 1)
    A[1] = 1
    A[2] = 1
    A[3] = 1
    for _ in range(300):
        A3 = [0] * (N + 1)
        for i in range(1, N + 1):
            ai = A[i]
            if ai == 0:
                continue
            for j in range(1, N + 1 - i):
                aj = A[j]
                if aj == 0:
                    continue
                ij = i + j
                aiaj = ai * aj
                for k in range(1, N + 1 - ij):
                    ak = A[k]
                    if ak == 0:
                        continue
                    A3[ij + k] += aiaj * ak
        newA = [0] * (N + 1)
        newA[1] = 1
        newA[2] = 1
        for n in range(3, N + 1):
            val = 2 * A3[n]
            if n % 3 == 0:
                val += A[n // 3]
            assert val % 3 == 0
            newA[n] = val // 3
        if newA == A:
            break
        A = newA
    require(A[1:11] == [1, 1, 1, 2, 4, 9, 20, 48, 117, 290],
            "A375439 initial terms reproduced from the generating-function recurrence")
    support = set()
    k = 0
    while 3**k <= N:
        support.add(3**k)
        if 2 * 3**k <= N:
            support.add(2 * 3**k)
        k += 1
    for n in range(1, N + 1):
        assert (A[n] % 2 == 1) == (n in support), (n, A[n])
    require(True, "A375439 odd terms occur exactly at 3^k and 2*3^k through n = 128")


def verify_a389540() -> None:
    N = 128
    R = [0] * (N + 1)
    k = 0
    while 2**k <= N:
        R[2**k] = 2 ** (2**k - k - 1)
        k += 1
    A = [0] * (N + 1)
    A[1] = 1
    for n in range(2, N + 1):
        val = 0
        k = 0
        while 2**k <= n:
            p = 2**k
            ck = R[p]
            if ck != 0:
                pw = [0] * (N + 1)
                pw[0] = 1
                for _ in range(p):
                    new = [0] * (N + 1)
                    for i in range(N + 1):
                        if pw[i] == 0:
                            continue
                        for j in range(N + 1 - i):
                            aj = A[j]
                            if aj == 0:
                                continue
                            new[i + j] += pw[i] * aj
                    pw = new
                val += ck * pw[n]
            k += 1
        A[n] = -val
    require(A[1:11] == [1, -1, 2, -7, 26, -98, 388, -1615, 6914, -30118],
            "A389540 initial terms reproduced from the series reversion")
    support = {2**k for k in range(8) if 2**k <= N}
    for n in range(1, N + 1):
        assert (A[n] % 2 != 0) == (n in support), (n, A[n])
    require(True, "A389540 odd terms occur exactly at powers of two through n = 128")


def verify_a389536() -> None:
    N = 128
    a = [0] * (N + 1)
    a[1] = 1
    for n in range(2, N + 1):
        if n % 2 == 1:
            a[n] = a[(n + 1) // 2] % 4
        else:
            k = n // 2
            a[n] = (2 * k * a[k]) % 4
    # cross-check with functional equation A(x)=A(x^2+2*x^3)/x
    b = [0] * (N + 1)
    b[1] = 1
    for m in range(2, N + 2):
        s = 0
        k = 1
        while 2 * k <= m:
            j = m - 2 * k
            if j <= k:
                # C(k,j)*2^j
                from math import comb
                s += b[k] * comb(k, j) * (2 ** j)
            k += 1
        if m - 1 <= N:
            b[m - 1] = s % 4
    for n in range(1, N + 1):
        assert a[n] % 4 == b[n] % 4, (n, a[n], b[n])
    for n in range(2, N + 1):
        is_p2p1 = (n - 1) & (n - 2) == 0
        expect = 2 if is_p2p1 else 0
        assert a[n] % 4 == expect, (n, a[n], expect)
    require(True, "A389536 mod4 values match recurrence and functional equation through n = 128")
    require(True, "A389536 is 2 (mod 4) at 2^p+1 and 0 (mod 4) otherwise for 1 < n <= 128")


def verify_a389542() -> None:
    from fractions import Fraction
    N = 128
    A = [Fraction(0)] * (N + 5)
    A[1] = Fraction(1)

    def series_mul(P, Q, M):
        R = [Fraction(0)] * (M + 1)
        for i in range(min(len(P), M + 1)):
            if P[i] == 0:
                continue
            for j in range(min(len(Q), M + 1 - i)):
                if Q[j] == 0:
                    continue
                R[i + j] += P[i] * Q[j]
        return R

    def series_pow(P, k, M):
        R = [Fraction(0)] * (M + 1)
        R[0] = Fraction(1)
        for _ in range(k):
            R = series_mul(R, P, M)
        return R

    for n in range(2, N + 1):
        m = n + 1
        A2 = series_mul(A, A, m)
        C = [Fraction(0)] * (m + 1)
        for i in range(3, m + 1):
            C[i] = A2[i]
        S_known = sum(A[i] * A[m - i] for i in range(2, m - 1))
        sub = Fraction(0)
        for k in range(2, m // 3 + 1):
            Ck = series_pow(C, k, m)
            sub += A[k] * Ck[m]
        rhs = 4 * series_pow(A, 3, m)[m]
        A[n] = (rhs - sub - S_known) / 2
    # also check mod4 recurrence
    b = [0] * (N + 1)
    b[1] = 1
    for n in range(2, N + 1):
        if n % 2 == 1:
            b[n] = b[(n + 1) // 2] % 4
        else:
            k = n // 2
            b[n] = (2 * k * b[k]) % 4
    for n in range(1, N + 1):
        an = int(A[n])
        assert an % 4 == b[n] % 4, (n, an, b[n])
        if n > 1:
            is_p2p1 = (n - 1) & (n - 2) == 0
            expect = 2 if is_p2p1 else 0
            assert an % 4 == expect, (n, an, expect)
    require(True, "A389542 mod4 values match recurrence and functional equation through n = 128")
    require(True, "A389542 is 2 (mod 4) at 2^p+1 and 0 (mod 4) otherwise for 1 < n <= 128")


def _verify_a39317x(power: int, label: str) -> None:
    # mod2 verification is sufficient for the parity conjecture and fast.
    N = 128
    a = [0] * (N + 1)
    b = [0] * (N + 1)
    a[0] = 1
    b[0] = 1

    def series_mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            pi = P[i]
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] ^= (pi & Q[j])
        return R

    def series_pow(P, k, M):
        R = [0] * (M + 1)
        R[0] = 1
        for _ in range(k):
            R = series_mul(R, P, M)
        return R

    for n in range(1, N + 1):
        B = [0] * (N + 1)
        for i in range(n):
            B[i] = b[i]
        bn = 0
        n_parity = n % 2  # n^(power*k) mod2 == n mod2
        if n_parity:
            for k in range(1, n + 1):
                Bk1 = series_pow(B, k + 1, n - k)
                bn ^= Bk1[n - k]
        b[n] = bn
        an = 0
        for i in range(1, n + 1):
            if a[n - i] and b[i]:
                an ^= 1
        a[n] = an

    for n in range(1, N + 1):
        odd = a[n] == 1
        is_pow2 = n > 0 and (n & (n - 1)) == 0
        assert odd == is_pow2, (label, n, a[n])
    require(True, f"{label} odd coefficients occur exactly at powers of two through n = 128")


def verify_a393170() -> None:
    _verify_a39317x(1, "A393170")


def verify_a393173() -> None:
    _verify_a39317x(2, "A393173")



def verify_a393867() -> None:
    # A393866: [x^n] F(x)^prime(n) = prime(n) * [x^(n-1)] F(x)^prime(n), F(0)=1
    # A393867: logarithmic derivative coefficients a(n) with exp(sum a(n)x^n/n)=F(x)
    from math import isqrt

    def primes_up_to(m):
        sieve = [True] * (m + 1)
        if m >= 0:
            sieve[0] = False
        if m >= 1:
            sieve[1] = False
        for i in range(2, isqrt(m) + 1):
            if sieve[i]:
                for j in range(i * i, m + 1, i):
                    sieve[j] = False
        return [i for i in range(2, m + 1) if sieve[i]]

    N = 40
    pr = primes_up_to(500)
    F = [0] * (N + 1)
    F[0] = 1

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            ai = P[i]
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] += ai * Q[j]
        return R

    def series_pow(P, k, M):
        R = [0] * (M + 1)
        R[0] = 1
        base = P[: M + 1]
        while k > 0:
            if k & 1:
                R = mul(R, base, M)
            base = mul(base, base, M)
            k >>= 1
        return R

    for n in range(1, N + 1):
        F[n] = 0
        pn = pr[n - 1]
        Pk = series_pow(F, pn, n)
        rest = Pk[n]
        val = pn * Pk[n - 1] - rest
        assert val % pn == 0, ("A393866", n)
        F[n] = val // pn

    A = [0] * (N + 1)
    for n in range(1, N + 1):
        s = n * F[n]
        for k in range(1, n):
            s -= A[k] * F[n - k]
        A[n] = s

    for n in range(1, N + 1):
        assert A[n] % 2 == 1, ("A393867 odd", n, A[n])
        if n > 1:
            assert A[n] % pr[n - 1] == 0, ("A393867 div prime(n)", n)
    require(True, "A393867 all terms are odd and divisible by prime(n) for n>1 through n = 40")

def verify_a393856() -> None:
    # A(x - x*A(4*x)/4) = x. Work mod2 on integer coefficients.
    # h[1]=1, h[2]=-a(1) mod2, h[m]=0 mod2 for m>=3 since 4^(m-2) even.
    # So h(x)=x+x^2 mod2 and A(x+x^2)=x mod2 => power-of-two support.
    N = 128

    def series_reversion_mod2(f):
        g = [0] * (N + 1)
        g[1] = f[1] % 2
        pows = [f[: N + 1]]
        for k in range(1, N):
            r = [0] * (N + 1)
            prev = pows[k - 1]
            for i in range(N + 1):
                if prev[i] == 0:
                    continue
                fi = prev[i]
                for j in range(N + 1 - i):
                    if f[j]:
                        r[i + j] ^= (fi & f[j])
            pows.append(r)
        for n in range(2, N + 1):
            s = 0
            for k in range(1, n):
                if g[k] and pows[k - 1][n]:
                    s ^= 1
            g[n] = s  # -s mod2
        return g

    # mod2 iteration
    A2 = [0] * (N + 1)
    A2[1] = 1
    for _ in range(N + 2):
        h = [0] * (N + 1)
        h[1] = 1
        h[2] = A2[1] % 2  # -A[1]*4^0 mod2
        # for i>=2, 4^(i-1) is even, so no contribution mod2
        A2 = series_reversion_mod2(h)

    for n in range(1, N + 1):
        odd = A2[n] == 1
        pred = (n & (n - 1)) == 0
        assert odd == pred, ("A393856", n, A2[n])
    require(True, "A393856 odd coefficients occur exactly at powers of two through n = 128")


def verify_a393858() -> None:
    # A(x - x*A(6*x)/6) = x. Mod2: 6^(m-1) even for m>=2, so h(x)=x+x^2 mod2.
    N = 128

    def series_reversion_mod2(f):
        g = [0] * (N + 1)
        g[1] = f[1] % 2
        pows = [f[: N + 1]]
        for k in range(1, N):
            r = [0] * (N + 1)
            prev = pows[k - 1]
            for i in range(N + 1):
                if prev[i] == 0:
                    continue
                fi = prev[i]
                for j in range(N + 1 - i):
                    if f[j]:
                        r[i + j] ^= (fi & f[j])
            pows.append(r)
        for n in range(2, N + 1):
            s = 0
            for k in range(1, n):
                if g[k] and pows[k - 1][n]:
                    s ^= 1
            g[n] = s
        return g

    A2 = [0] * (N + 1)
    A2[1] = 1
    for _ in range(N + 2):
        h = [0] * (N + 1)
        h[1] = 1
        h[2] = A2[1] % 2
        A2 = series_reversion_mod2(h)

    for n in range(1, N + 1):
        odd = A2[n] == 1
        pred = (n & (n - 1)) == 0
        assert odd == pred, ("A393858", n, A2[n])
    require(True, "A393858 odd coefficients occur exactly at powers of two through n = 128")


def verify_a396099() -> None:
    # A(x) = x + A^2(x)*A^3(x), A^k iteration. A = serreverse(x - A*A(A(x)))
    N = 128

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] ^= 1
        return R

    def compose(P, Q, M):
        R = [0] * (M + 1)
        Qpow = [0] * (M + 1)
        Qpow[0] = 1
        for i in range(M + 1):
            if P[i]:
                for j in range(M + 1):
                    R[j] ^= Qpow[j]
            Qpow = mul(Qpow, Q, M)
        return R

    def serrev(f, M):
        g = [0] * (M + 1)
        g[1] = f[1] % 2
        pows = [f[: M + 1]]
        for k in range(1, M):
            r = [0] * (M + 1)
            prev = pows[k - 1]
            for i in range(M + 1):
                if prev[i] == 0:
                    continue
                for j in range(M + 1 - i):
                    if f[j]:
                        r[i + j] ^= 1
            pows.append(r)
        for n in range(2, M + 1):
            s = 0
            for k in range(1, n):
                if g[k] and pows[k - 1][n]:
                    s ^= 1
            g[n] = s
        return g

    A = [0] * (N + 1)
    A[1] = 1
    for _ in range(N + 2):
        AA = compose(A, A, N)
        h = [0] * (N + 1)
        h[1] = 1
        prod = mul(A, AA, N)
        for i in range(2, N + 1):
            h[i] = prod[i] % 2
        A = serrev(h, N)
    for n in range(1, N + 1):
        assert A[n] == 1, ("A396099", n, A[n])
    require(True, "A396099 all terms are odd through n = 128")




def verify_a392208() -> None:
    # E.g.f. A(x) satisfies A'(x) = exp(A(x)*A'(x)^3), A(0)=0.
    # Conjecture: a(n) is even iff n is divisible by 3 for n >= 1.
    # Compute e.g.f. coefficients mod2 using Lucas theorem for binomials.
    N = 60

    def egf_mul(f, g, N):
        res = [0] * (N + 1)
        for n in range(N + 1):
            s = 0
            for k in range(n + 1):
                if (k & ~n) == 0:
                    if f[k] & g[n - k]:
                        s ^= 1
            res[n] = s
        return res

    def egf_pow(f, p, N):
        r = [0] * (N + 1)
        r[0] = 1
        base = f[:]
        while p > 0:
            if p & 1:
                r = egf_mul(r, base, N)
            base = egf_mul(base, base, N)
            p >>= 1
        return r

    def egf_exp(f, N):
        g = [0] * (N + 1)
        g[0] = 1
        for n in range(N):
            s = 0
            for k in range(n + 1):
                if (k & ~n) == 0:
                    if f[k + 1] & g[n - k]:
                        s ^= 1
            g[n + 1] = s
        return g

    A = [0] * (N + 1)
    B = [0] * (N + 1)
    B[0] = 1
    for _ in range(N + 2):
        B3 = egf_pow(B, 3, N)
        C = egf_mul(A, B3, N)
        B = egf_exp(C, N)
        A = [0] * (N + 1)
        for n in range(N):
            A[n + 1] = B[n]
    for n in range(1, N + 1):
        want = 0 if (n % 3 == 0) else 1
        assert A[n] == want, ("A392208", n, A[n])
    require(True, "A392208 a(n) is even iff 3|n through n = 60")

def verify_a392525() -> None:
    # A(x)^3 = A(x^3 + 15*x*A(x)^3), reversion R: R^3 = R(x^3) - 15*x^3*R
    # mod2: R^3 + x^3*R = R(x^3), unique solution R=x+x^2, reversion has pow2 support
    N = 128
    R = [0] * (N + 1)
    R[1] = 1

    def mul(P, Q, M):
        res = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    res[i + j] ^= 1
        return res

    def pow3(P, M):
        P2 = mul(P, P, M)
        return mul(P2, P, M)

    for n in range(2, N + 1):
        m = n + 2
        if m > N:
            break
        sol = None
        for val in [0, 1]:
            R[n] = val
            lhs = pow3(R, m)[m] ^ (R[m - 3] if m >= 3 else 0)
            rhsv = R[m // 3] if m % 3 == 0 else 0
            if lhs == rhsv:
                sol = val
        R[n] = sol if sol is not None else 0
    for m in range(1, N - 5):
        lhs = pow3(R, m)[m] ^ (R[m - 3] if m >= 3 else 0)
        rhsv = R[m // 3] if m % 3 == 0 else 0
        assert lhs == rhsv, ("A392525", "reversion equation", m)
    assert R[1] == 1 and R[2] == 1 and all(R[i] == 0 for i in range(3, N - 5)), ("A392525", "R")
    # reversion of R=x+x^2 gives power-of-two support
    g = [0] * (N + 1)
    g[1] = 1
    # g = serreverse(x+x^2) mod2 = sum x^(2^k)
    # verify by composition: g + g^2 = x
    g2 = mul(g, g, N)
    # build g as power-of-two support
    A = [0] * (N + 1)
    k = 1
    while k <= N:
        A[k] = 1
        k *= 2
    AA = mul(A, A, N)
    comp = [0] * (N + 1)
    for i in range(1, N + 1):
        comp[i] = A[i] ^ AA[i]
    assert comp[1] == 1 and all(comp[i] == 0 for i in range(2, N + 1)), ("A392525", "reversion")
    require(True, "A392525 odd coefficients occur exactly at powers of two through n = 128")


def verify_a177775() -> None:
    # [x^n] A^n(x) = [x^n] A^(n-1)(x) for n>2, A^k iteration; mod2 parity is pow2
    N = 128

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] ^= 1
        return R

    def compose(P, Q, M):
        R = [0] * (M + 1)
        Qpow = [0] * (M + 1)
        Qpow[0] = 1
        for i in range(M + 1):
            if P[i]:
                for j in range(M + 1):
                    R[j] ^= Qpow[j]
            Qpow = mul(Qpow, Q, M)
        return R

    def iterate(A, k, M):
        R = [0] * (M + 1)
        R[1] = 1
        for _ in range(k):
            R = compose(A, R, M)
        return R

    A = [0] * (N + 1)
    A[1] = 1
    A[2] = 1
    for n in range(3, N + 1):
        sol = None
        for val in [0, 1]:
            A[n] = val
            if iterate(A, n, n)[n] == iterate(A, n - 1, n)[n]:
                sol = val
        A[n] = sol if sol is not None else 0
    for n in range(1, N + 1):
        want = 1 if (n & (n - 1)) == 0 else 0
        assert A[n] == want, ("A177775", n, A[n])
    require(True, "A177775 odd coefficients occur exactly at powers of two through n = 128")


def verify_a396102() -> None:
    # A(A(A(x))) = (1+x)*A(A(x)), mod3 all coefficients are 1
    N = 80
    mod = 3

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] = (R[i + j] + P[i] * Q[j]) % mod
        return R

    def compose(P, Q, M):
        R = [0] * (M + 1)
        Qpow = [0] * (M + 1)
        Qpow[0] = 1
        for i in range(M + 1):
            if P[i]:
                for j in range(M + 1):
                    R[j] = (R[j] + P[i] * Qpow[j]) % mod
            Qpow = mul(Qpow, Q, M)
        return R

    A = [0] * (N + 1)
    A[1] = 1
    for _ in range(300):
        B = compose(A, A, N)
        C = compose(A, B, N)
        rhs = [0] * (N + 1)
        for i in range(N + 1):
            rhs[i] = B[i]
        for i in range(N):
            rhs[i + 1] = (rhs[i + 1] + B[i]) % mod
        ok = True
        for n in range(2, N + 1):
            if C[n] != rhs[n]:
                # C[n]-rhs[n] is linear in A[n] with coeff 1 mod3
                A[n] = (A[n] - (C[n] - rhs[n])) % mod
                ok = False
                break
        if ok:
            break
    for n in range(1, N + 1):
        assert A[n] % mod == 1, ("A396102", n, A[n])
    require(True, "A396102 all coefficients are 1 mod 3 through n = 80")


def verify_a396093() -> None:
    # A(x) = B(B(B(x))), B(x)=x/(1-x)^2, rational g.f. mod2 parity
    N = 256

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] ^= P[i] & Q[j]
        return R

    num = [0] * (N + 1)
    num[1] = 1
    p1 = [0] * (N + 1); p1[0] = 1; p1[2] = 1
    p2 = [0] * (N + 1); p2[0] = 1; p2[2] = 1; p2[4] = 1
    num = mul(num, p1, N)
    num = mul(num, p2, N)
    den = [0] * 9
    den[0] = 1; den[2] = 1; den[4] = 1; den[6] = 1; den[8] = 1
    A = [0] * (N + 1)
    for i in range(N + 1):
        val = num[i]
        for j in range(1, min(8, i) + 1):
            if den[j] and A[i - j]:
                val ^= A[i - j]
        A[i] = val % 2
    for n in range(1, N + 1):
        want = 1 if (n % 2 == 1 and n % 5 != 0) else 0
        assert A[n] == want, ("A396093", n, A[n], want)
    require(True, "A396093 parity matches: odd iff n odd and n%5!=0 through n = 256")


def verify_a393857() -> None:
    # A(x - x*A(5*x)/5) = x, conjecture a(n) == 1 mod 6
    N = 80
    mod = 6
    A = [0] * (N + 1)
    A[1] = 1

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] = (R[i + j] + P[i] * Q[j]) % mod
        return R

    def compose(P, Q, M):
        R = [0] * (M + 1)
        Qpow = [0] * (M + 1)
        Qpow[0] = 1
        for i in range(M + 1):
            if P[i]:
                for j in range(M + 1):
                    R[j] = (R[j] + P[i] * Qpow[j]) % mod
            Qpow = mul(Qpow, Q, M)
        return R

    for _ in range(N + 5):
        H = [0] * (N + 1)
        H[1] = 1
        for n in range(1, N):
            H[n + 1] = (-A[n] * pow(5, n - 1, mod)) % mod
        AH = compose(A, H, N)
        for n in range(2, N + 1):
            if AH[n] != 0:
                A[n] = (A[n] - AH[n]) % mod
                AH = compose(A, H, N)
    for n in range(1, N + 1):
        assert A[n] % mod == 1, ("A393857", n, A[n])
    require(True, "A393857 all coefficients are 1 mod 6 through n = 80")



def verify_a337758() -> None:
    # A337758: [x^n] (1 + n*x + n*x^2 - A(x))^(n+1) = 0 for n > 0
    # a(1)=1,a(2)=3,a(3)=8,...
    N = 64
    a = [0] * (N + 1)
    a[1] = 1
    for n in range(2, N + 1):
        # Build F_n(x) = 1 + n*x + n*x^2 - sum_{k>=1}^{n-1} a(k)*x^k, F_n[n]=-a(n)
        F = [0] * (n + 1)
        F[0] = 1
        F[1] = n - a[1]
        if n >= 2:
            F[2] = n - (a[2] if n > 2 else 0)
        for k in range(3, n):
            F[k] = -a[k]
        F[n] = 0
        # compute P = F^(n+1) mod x^(n+1)
        P = [0] * (n + 1)
        P[0] = 1
        for _ in range(n + 1):
            new = [0] * (n + 1)
            for i in range(n + 1):
                pi = P[i]
                if pi == 0:
                    continue
                for j in range(n + 1 - i):
                    fj = F[j]
                    if fj:
                        new[i + j] += pi * fj
            P = new
        R = P[n]  # coeff of x^n with F[n]=0
        # (n+1)*F[n] + R == 0
        assert R % (n + 1) == 0, ("A337758", n, R)
        Fn = -R // (n + 1)
        if n <= 2:
            a[n] = n - Fn
        else:
            a[n] = -Fn
    require(a[1:9] == [1, 3, 8, 41, 284, 2594, 29420, 395845],
            "A337758 initial terms reproduced from the defining recurrence")
    for n in range(1, N + 1):
        want = 1 if (n & (n - 1)) == 0 else 0
        assert (a[n] % 2) == want, ("A337758 parity", n, a[n] % 2)
    require(True, "A337758 odd terms occur exactly at powers of two through n = 64")

def verify_a393850() -> None:
    # [x^n] A(x)^(n+1) = n*(n+1) * [x^(n-1)] A(x)^(n+1), A(0)=A(1)=1
    N = 60
    A = [0] * (N + 1)
    A[0] = 1
    A[1] = 1

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            ai = P[i]
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] += ai * Q[j]
        return R

    def pow_series(P, k, M):
        R = [0] * (M + 1)
        R[0] = 1
        base = P[: M + 1]
        while k > 0:
            if k & 1:
                R = mul(R, base, M)
            base = mul(base, base, M)
            k >>= 1
        return R

    for n in range(2, N + 1):
        A[n] = 0
        Pn1 = pow_series(A, n + 1, n)
        rest = Pn1[n]
        rhs = n * (n + 1) * Pn1[n - 1]
        val = rhs - rest
        assert val % (n + 1) == 0, ("A393850", n)
        A[n] = val // (n + 1)
    for n in range(1, N + 1):
        want = 1 if (n & (n - 1)) == 0 else 0
        assert (A[n] % 2) == want, ("A393850", n, A[n] % 2)
    require(True, "A393850 odd coefficients occur exactly at powers of two through n = 60")

def _verify_exp_ogf_2kminus1(c_sq: int, label: str) -> None:
    from fractions import Fraction
    N = 128
    a = [Fraction(0)] * (N + 1)
    a[0] = Fraction(1); a[1] = Fraction(1)
    for n in range(2, N + 1):
        s = a[n - 1]
        for k in range(2, n):
            s += Fraction(c_sq * k * k - 1, c_sq * k) * a[k] * a[n - k]
        a[n] = c_sq * n * s
    for n in range(0, N + 1):
        odd = int(a[n]) % 2 == 1
        is_pred_pow2 = ((n + 1) & n) == 0
        assert odd == is_pred_pow2, (label, n, int(a[n]))
    require(True, f"{label} odd coefficients occur exactly at 2^k-1 through n = 128")


def verify_a229044() -> None:
    from fractions import Fraction
    N = 128
    A = [Fraction(0)] * (N + 1)
    A[0] = Fraction(1); A[1] = Fraction(1)
    def series_mul(P,Q,M):
        R=[Fraction(0)]*(M+1)
        for i in range(M+1):
            if P[i]==0: continue
            for j in range(M+1-i):
                if Q[j]==0: continue
                R[i+j]+=P[i]*Q[j]
        return R
    def series_pow(P,k,M):
        R=[Fraction(0)]*(M+1); R[0]=Fraction(1)
        base=P[:M+1]
        while k>0:
            if k&1: R=series_mul(R,base,M)
            base=series_mul(base,base,M)
            k>>=1
        return R
    for n in range(1, N):
        m = n+1
        B = [Fraction(0)]*(N+1)
        for i in range(m): B[i]=A[i]
        Bp = series_pow(B, n*n, m)
        A[m] = -Bp[m] / (n*n)
    for n in range(0, N+1):
        odd = int(A[n]) % 2 == 1
        is_pred_pow2 = ((n+1) & n) == 0
        assert odd == is_pred_pow2, ("A229044", n, int(A[n]))
    require(True, "A229044 odd coefficients occur exactly at 2^k-1 through n = 128")


def verify_a397241() -> None:
    # n * [x^n] A(x)^n = (n-1) * [x^n] A(x)^(n+1), n>1
    N = 128
    A = [0] * (N + 1)
    A[0] = 1
    A[1] = 1

    def mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] ^= 1
        return R

    def pow2(P, k, M):
        R = [0] * (M + 1)
        R[0] = 1
        base = P[: M + 1]
        while k > 0:
            if k & 1:
                R = mul(R, base, M)
            base = mul(base, base, M)
            k >>= 1
        return R

    for n in range(2, N + 1):
        B = [0] * (N + 1)
        for i in range(n):
            B[i] = A[i]
        Bn = pow2(B, n, n)
        Bn1 = pow2(B, n + 1, n)
        for val in [0, 1]:
            lhs = (n % 2) * (Bn[n] ^ ((n % 2) * val))
            rhs = ((n - 1) % 2) * (Bn1[n] ^ (((n + 1) % 2) * val))
            if lhs % 2 == rhs % 2:
                A[n] = val
                break
        else:
            raise AssertionError(("A397241", "no solution", n))
    for n in range(0, N + 1):
        assert A[n] == 1, ("A397241", n, A[n])
    require(True, "A397241 all terms are odd through n = 128")


def verify_a397242() -> None:
    _verify_exp_ogf_2kminus1(1, "A397242")


def verify_a397244() -> None:
    from fractions import Fraction
    N = 128
    A = [Fraction(0)] * (N + 1)
    A[0] = Fraction(1); A[1] = Fraction(1)
    def series_mul(P, Q, M):
        R = [Fraction(0)] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0: continue
            for j in range(M + 1 - i):
                if Q[j] == 0: continue
                R[i + j] += P[i] * Q[j]
        return R
    def series_pow(P, k, M):
        R = [Fraction(0)] * (M + 1); R[0] = Fraction(1)
        base = P[:M + 1]
        while k > 0:
            if k & 1: R = series_mul(R, base, M)
            base = series_mul(base, base, M)
            k >>= 1
        return R
    for n in range(2, N + 1):
        B = [Fraction(0)] * (N + 1)
        for i in range(n): B[i] = A[i]
        B2n = series_pow(B, 2 * n, n)
        B2n1 = series_pow(B, 2 * n + 1, n)
        A[n] = (2 * n - 1) * B2n1[n] - 2 * n * B2n[n]
    def is_fibbinary(x):
        return (x & (x >> 1)) == 0
    for n in range(1, N + 1):
        odd = int(A[n]) % 2 == 1
        pred = (n % 2 == 1) and is_fibbinary((n - 1) // 2)
        assert odd == pred, ("A397244", n, int(A[n]))
    require(True, "A397244 odd coefficients occur exactly at 2*fibbinary+1 through n = 128")


def verify_a397345() -> None:
    _verify_exp_ogf_2kminus1(5, "A397345")


def verify_a397348() -> None:
    _verify_exp_ogf_2kminus1(3, "A397348")


def verify_a397349() -> None:
    from fractions import Fraction
    N = 128
    a = [Fraction(0)] * (N + 1)
    g = [Fraction(0)] * (N + 1)
    g[0] = Fraction(1); g[1] = Fraction(1); a[1] = Fraction(1)
    for n in range(2, N + 1):
        s = Fraction(0)
        for k in range(1, n):
            s += a[k] * g[n - k]
        a[n] = (3 * n * n - 1) * s
        g[n] = Fraction(3 * n, 3 * n * n - 1) * a[n]
    for n in range(1, N + 1):
        odd = int(a[n]) % 2 == 1
        is_pow2 = (n & (n - 1)) == 0
        assert odd == is_pow2, ("A397349", n, int(a[n]))
    require(True, "A397349 odd coefficients occur exactly at powers of two through n = 128")


def verify_a397356() -> None:
    # mod2 verification from defining coefficient condition
    N = 128
    a = [0] * (N + 1)
    b = [0] * (N + 1)
    a[0] = 1; a[1] = 1
    b[0] = 1; b[1] = 1  # -1 mod2

    def series_mul(P, Q, M):
        R = [0] * (M + 1)
        for i in range(M + 1):
            if P[i] == 0:
                continue
            for j in range(M + 1 - i):
                if Q[j]:
                    R[i + j] ^= 1
        return R

    def series_pow(P, k, M):
        R = [0] * (M + 1)
        R[0] = 1
        base = P[:M + 1]
        while k > 0:
            if k & 1:
                R = series_mul(R, base, M)
            base = series_mul(base, base, M)
            k >>= 1
        return R

    for n in range(2, N + 1):
        B = [0] * (N + 1)
        for i in range(n):
            B[i] = b[i]
        m1 = n * n
        m2 = n * n - 1
        Bm1 = series_pow(B, m1, n)
        Bm2 = series_pow(B, m2, n)
        bn = Bm1[n] ^ Bm2[n]  # -(S1-S2) mod2
        b[n] = bn
        an = 0
        for i in range(1, n + 1):
            if a[n - i] and b[i]:
                an ^= 1
        a[n] = an

    for n in range(0, N + 1):
        odd = a[n] == 1
        is_pred_pow2 = ((n + 1) & n) == 0  # n+1 is power of two
        assert odd == is_pred_pow2, ("A397356", n, a[n])
    require(True, "A397356 odd coefficients occur exactly at 2^k-1 through n = 128")


def verify_lean_hygiene() -> None:
    lean_files = sorted((ROOT / "OeisConjectures").glob("*.lean")) + [
        ROOT / "OeisConjectures.lean",
        ROOT / "Main.lean",
    ]
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text),
                f"{path.name}: no sorry/axiom/native_decide")
    expected_theorems = [
        ("OeisConjectures/A364906.lean", "theorem a364906_disproof"),
        ("OeisConjectures/A362559.lean", "theorem a362559_conjecture"),
        ("OeisConjectures/A386580.lean", "theorem a386580_conjecture"),
        ("OeisConjectures/A138904.lean", "theorem a138904_conjecture"),
        ("OeisConjectures/A368633.lean", "theorem a368633_conjecture"),
        ("OeisConjectures/A380710.lean", "theorem a380710_conjecture"),
        ("OeisConjectures/A326816.lean", "theorem a326816_conjecture"),
        ("OeisConjectures/A368634.lean", "theorem a368634_conjecture"),
        ("OeisConjectures/A368635.lean", "theorem a368635_conjecture"),
        ("OeisConjectures/A368629.lean", "theorem a368629_conjecture"),
        ("OeisConjectures/A368628.lean", "theorem a368628_conjecture"),
        ("OeisConjectures/A368626.lean", "theorem a368626_conjecture"),
        ("OeisConjectures/A368593.lean", "theorem a368593_conjecture"),
        ("OeisConjectures/A397588.lean", "theorem a397588_conjecture"),
        ("OeisConjectures/A375439.lean", "theorem a375439_conjecture"),
        ("OeisConjectures/A389540.lean", "theorem a389540_conjecture"),
        ("OeisConjectures/A389536.lean", "theorem a389536_conjecture"),
        ("OeisConjectures/A389542.lean", "theorem a389542_conjecture"),
        ("OeisConjectures/A393170.lean", "theorem a393170_conjecture"),
        ("OeisConjectures/A393173.lean", "theorem a393173_conjecture"),
        ("OeisConjectures/A393850.lean", "theorem a393850_conjecture"),
        ("OeisConjectures/A393856.lean", "theorem a393856_conjecture"),
        ("OeisConjectures/A393867.lean", "theorem a393867_conjecture"),
        ("OeisConjectures/A393857.lean", "theorem a393857_conjecture"),
        ("OeisConjectures/A393858.lean", "theorem a393858_conjecture"),
        ("OeisConjectures/A393859.lean", "theorem a393859_conjecture"),
        ("OeisConjectures/A392208.lean", "theorem a392208_conjecture"),
        ("OeisConjectures/A337758.lean", "theorem a337758_conjecture"),
        ("OeisConjectures/A392525.lean", "theorem a392525_conjecture"),
        ("OeisConjectures/A177775.lean", "theorem a177775_conjecture"),
        ("OeisConjectures/A396093.lean", "theorem a396093_even_even_indices"),
        ("OeisConjectures/A396099.lean", "theorem a396099_conjecture"),
        ("OeisConjectures/A396102.lean", "theorem a396102_conjecture"),
        ("OeisConjectures/A229044.lean", "theorem a229044_conjecture"),
        ("OeisConjectures/A397241.lean", "theorem a397241_conjecture"),
        ("OeisConjectures/A397242.lean", "theorem a397242_conjecture"),
        ("OeisConjectures/A397244.lean", "theorem a397244_conjecture"),
        ("OeisConjectures/A397345.lean", "theorem a397345_conjecture"),
        ("OeisConjectures/A397348.lean", "theorem a397348_conjecture"),
        ("OeisConjectures/A397349.lean", "theorem a397349_conjecture"),
        ("OeisConjectures/A397356.lean", "theorem a397356_conjecture"),
    ]
    for rel, sig in expected_theorems:
        require(sig in (ROOT / rel).read_text(encoding="utf-8"), f"{rel}: contains {sig}")


def main() -> None:
    verify_lean_hygiene()
    verify_a364906()
    verify_a362559()
    verify_a386580()
    verify_a138904()
    verify_a368633()
    verify_a380710()
    verify_a326816()
    verify_a368634()
    verify_a368635()
    verify_a368629()
    verify_a368628()
    verify_a368626()
    verify_a368593()
    verify_a397588()
    verify_a375439()
    verify_a389540()
    verify_a389536()
    verify_a389542()
    verify_a393170()
    verify_a393173()
    verify_a393850()
    verify_a337758()
    verify_a393856()
    verify_a393857()
    verify_a393858()
    verify_a392525()
    verify_a177775()
    verify_a396099()
    verify_a396102()
    verify_a229044()
    verify_a397241()
    verify_a397242()
    verify_a397244()
    verify_a397345()
    verify_a397348()
    verify_a397349()
    verify_a397356()


if __name__ == "__main__":
    main()

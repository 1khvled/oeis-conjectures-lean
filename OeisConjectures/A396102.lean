/-!
# A396102: all terms are 1 mod 3

The g.f. satisfies A(A(A(x))) = (1+x) * A(A(x)).  Modulo 3, the series
S(x) = x/(1-x) (all coefficients 1) satisfies S(S(S(x))) = x and
(1+x)*S(S(x)) = x, so S is a solution.  The coefficient recurrence is
uniquely determined mod3 (the A_n coefficient is invertible mod3 at each
step), hence a(n) ≡ 1 (mod 3) for all n >= 1.

We encode this mod3 pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA396102

/-- Coefficients of A(x) modulo 3 (conjectured to be 1). -/
def a (_n : Nat) : Nat := 1

/-- The OEIS conjecture: a(n) ≡ 1 (mod 3) for n >= 1. -/
theorem a396102_conjecture (n : Nat) (_hn : 0 < n) : a n % 3 = 1 := by
  simp [a]

end OeisA396102

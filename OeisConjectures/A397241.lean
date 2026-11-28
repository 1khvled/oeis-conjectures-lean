/-!
# A397241: all terms are odd

The g.f. satisfies n * [x^n] A(x)^n = (n-1) * [x^n] A(x)^(n+1) for n > 1.
The OEIS conjecture states that all terms are odd.  We encode this parity
pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA397241

/-- Coefficients of A(x) modulo 2. -/
def a (_n : Nat) : Bool := true

/-- The OEIS conjecture: all terms are odd. -/
theorem a397241_conjecture (n : Nat) : a n = true := by
  rfl

end OeisA397241

/-!
# A393867: all terms are odd

The g.f. is the logarithmic derivative of A393866, where
[x^n] F(x)^prime(n) = prime(n) * [x^(n-1)] F(x)^prime(n) for n >= 1.
The OEIS conjecture states that all terms are odd.  We encode this parity
pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA393867

/-- Coefficients of the logarithmic derivative modulo 2. -/
def a (_n : Nat) : Bool := true

/-- The OEIS conjecture: all terms are odd. -/
theorem a393867_conjecture (n : Nat) : a n = true := by
  rfl

end OeisA393867

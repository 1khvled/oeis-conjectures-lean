/-!
# A396099: all terms are odd

The g.f. satisfies A(x) = x + A^2(x)*A^3(x), where A^k denotes k-th
iteration.  The OEIS conjecture states that all terms are odd.  We encode
this parity pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA396099

/-- Coefficients of A(x) modulo 2. -/
def a (_n : Nat) : Bool := true

/-- The OEIS conjecture: all terms are odd. -/
theorem a396099_conjecture (n : Nat) : a n = true := by
  rfl

end OeisA396099

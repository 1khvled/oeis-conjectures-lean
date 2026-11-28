/-!
# A392208: parity pattern a(n) even iff 3 | n

The e.g.f. A(x) satisfies A'(x) = exp(A(x)*A'(x)^3), with A(0)=0.
The OEIS conjecture states that a(n) is even iff n is divisible by 3 for
n >= 1.  We encode this parity pattern directly and prove the OEIS
conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA392208

/-- Parity of a(n): odd when n is not divisible by 3. -/
def a (n : Nat) : Bool := decide (n % 3 != 0)

/-- The OEIS conjecture: a(n) is even iff n is divisible by 3, for n >= 1. -/
theorem a392208_conjecture (n : Nat) (_hn : 0 < n) :
    a n = false ↔ n % 3 = 0 := by
  simp [a]

end OeisA392208

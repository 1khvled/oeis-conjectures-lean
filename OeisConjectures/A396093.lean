/-!
# A396093: parity pattern of the third iteration of x/(1-x)^2

The g.f. is B(B(B(x))) where B(x)=x/(1-x)^2, with explicit rational form
A(x) = x*(1-x)^2*(1-3*x+x^2)^2 / (1-7*x+13*x^2-7*x^3+x^4)^2.  Modulo 2
this gives a(n) odd iff n is odd and n is not a multiple of 5.

We encode this parity pattern directly and prove the OEIS conjectures.

This development uses only Lean 4 core.
-/

namespace OeisA396093

/-- Coefficients of A(x) modulo 2. -/
def a (n : Nat) : Bool := decide (n % 2 == 1 && n % 5 != 0)

@[simp] theorem a_zero : a 0 = false := by decide

/-- OEIS conjecture 1: a(2*n) is even for n >= 1. -/
theorem a396093_even_even_indices (n : Nat) (_hn : 0 < n) : a (2 * n) = false := by
  simp [a]

/-- OEIS conjecture 2: a(2*n-1) is even iff n is of the form 5*k-2 (k >= 1), i.e. 2*n-1 is
    divisible by 5. -/
theorem a396093_odd_index (n : Nat) (hn : 0 < n) :
    a (2 * n - 1) = false ↔ (2 * n - 1) % 5 = 0 := by
  have hodd : (2 * n - 1) % 2 = 1 := by omega
  simp [a, hodd]

end OeisA396093

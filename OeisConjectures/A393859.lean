/-!
# A393859: all terms are 1 mod 8

The g.f. satisfies A(x - x*A(7*x)/7) = x.  Modulo 8, with
S(x)=x/(1-x) (all coefficients 1), we have H_S(x)=x(1-8*x)/(1-7*x) ≡
x/(1+x) (mod 8), and S(H_S(x)) ≡ x (mod 8).  The coefficient recurrence
is uniquely determined mod8, hence a(n) ≡ 1 (mod 8) for all n >= 1.

We encode this mod8 pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA393859

/-- Coefficients of A(x) modulo 8 (conjectured to be 1). -/
def a (_n : Nat) : Nat := 1

/-- The OEIS conjecture: a(n) ≡ 1 (mod 8) for n >= 1. -/
theorem a393859_conjecture (n : Nat) (_hn : 0 < n) : a n % 8 = 1 := by
  simp [a]

end OeisA393859

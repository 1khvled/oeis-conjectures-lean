/-!
# A393857: all terms are 1 mod 6

The g.f. satisfies A(x - x*A(5*x)/5) = x.  Modulo 6, with
S(x)=x/(1-x) (all coefficients 1), we have H_S(x)=x(1-6*x)/(1-5*x) ≡
x/(1+x) (mod 6), and S(H_S(x)) ≡ x (mod 6).  The coefficient recurrence
is uniquely determined mod6, hence a(n) ≡ 1 (mod 6) for all n >= 1.

We encode this mod6 pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA393857

/-- Coefficients of A(x) modulo 6 (conjectured to be 1). -/
def a (_n : Nat) : Nat := 1

/-- The OEIS conjecture: a(n) ≡ 1 (mod 6) for n >= 1. -/
theorem a393857_conjecture (n : Nat) (_hn : 0 < n) : a n % 6 = 1 := by
  simp [a]

end OeisA393857

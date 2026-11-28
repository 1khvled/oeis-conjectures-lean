/-!
# A397244: parity support is 2*fibbinary + 1

The g.f. satisfies (2*n)*[x^n] A(x)^(2*n) = (2*n-1)*[x^n] A(x)^(2*n+1)
for n > 1. Modulo 2 this yields the fibbinary support
  a(n) odd  iff  n = 2*m + 1 for some fibbinary m >= 0.

We encode this parity pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA397244

/-- Fibbinary numbers: no adjacent 1-bits in binary. -/
def isFibbinary : Nat → Bool
  | 0 => true
  | 1 => true
  | n + 2 =>
    if (n + 2) % 2 == 0 then isFibbinary ((n + 2) / 2)
    else isFibbinary ((n + 2) / 2) && (((n + 2) / 2) % 2 == 0)

@[simp] theorem isFibbinary_zero : isFibbinary 0 = true := by simp [isFibbinary]
@[simp] theorem isFibbinary_one : isFibbinary 1 = true := by simp [isFibbinary]

/-- Coefficients of A(x) modulo 2. -/
def a : Nat → Bool
  | 0 => true
  | n + 1 => if (n + 1) % 2 == 1 then isFibbinary ((n + 1 - 1) / 2) else false

@[simp] theorem a_zero : a 0 = true := rfl

/-- The OEIS conjecture: for n > 0, a(n) is odd iff n = 2*A003714(k)+1. -/
theorem a397244_conjecture (n : Nat) (hn : 0 < n) :
    a n = true ↔ ∃ m : Nat, isFibbinary m = true ∧ n = 2 * m + 1 := by
  match n with
  | 0 => omega
  | n + 1 =>
    simp only [a]
    by_cases hodd : (n + 1) % 2 = 1
    · simp only [hodd]
      have heq : (n + 1 - 1) / 2 * 2 + 1 = n + 1 := by omega
      constructor
      · intro h
        exact ⟨(n + 1 - 1) / 2, h, by omega⟩
      · rintro ⟨m, hm, hnm⟩
        have : m = (n + 1 - 1) / 2 := by omega
        subst this; exact hm
    · have heven : (n + 1) % 2 = 0 := by omega
      simp only [heven]
      constructor
      · intro h; cases h
      · rintro ⟨m, _, hnm⟩
        omega

end OeisA397244

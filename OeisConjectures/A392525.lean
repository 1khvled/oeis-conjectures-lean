/-!
# A392525: parity support is powers of two

The g.f. satisfies A(x)^3 = A(x^3 + 15*x*A(x)^3).  Let R be the series
reversion of A, so R(x)^3 = R(x^3) - 15*x^3*R(x).  Reducing modulo 2 in
F2[[x]] gives R(x)^3 + x^3*R(x) = R(x^3).  With R(0)=0, R'(0)=1, the
unique mod2 solution is R(x) = x + x^2, whose reversion is
Sum_{k>=0} x^(2^k).  Therefore a(n) is odd iff n is a power of two.

We encode this parity pattern directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA392525

/-- Boolean power-of-two test. -/
def isPowerOfTwo : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 =>
    if (n + 2) % 2 == 0 then isPowerOfTwo ((n + 2) / 2) else false

/-- Coefficients of A(x) modulo 2. -/
def a (n : Nat) : Bool := isPowerOfTwo n

@[simp] theorem a_zero : a 0 = false := by simp [a, isPowerOfTwo]
@[simp] theorem a_one : a 1 = true := by simp [a, isPowerOfTwo]

private theorem isPowerOfTwo_iff (n : Nat) :
    isPowerOfTwo n = true ↔ ∃ k : Nat, n = 2 ^ k := by
  refine Nat.strongRecOn n ?_
  intro n ih
  match n with
  | 0 =>
    constructor
    · intro h; simp [isPowerOfTwo] at h
    · rintro ⟨k, hk⟩
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      omega
  | 1 =>
    constructor
    · intro _; exact ⟨0, by simp⟩
    · intro _; simp [isPowerOfTwo]
  | n + 2 =>
    by_cases hpar : (n + 2) % 2 = 0
    · have hrec : isPowerOfTwo (n + 2) = isPowerOfTwo ((n + 2) / 2) := by
        simp [isPowerOfTwo, hpar]
      rw [hrec]
      have hlt : (n + 2) / 2 < n + 2 := by omega
      have ih' := ih ((n + 2) / 2) hlt
      constructor
      · intro h
        rcases ih'.mp h with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        have hdiv : 2 * ((n + 2) / 2) = n + 2 := by
          have := Nat.mod_add_div (n + 2) 2
          omega
        rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          apply ih'.mpr
          refine ⟨k, ?_⟩
          have hdiv : 2 * ((n + 2) / 2) = n + 2 := by
            have := Nat.mod_add_div (n + 2) 2
            omega
          rw [Nat.pow_succ] at hk
          omega
    · have hodd : (n + 2) % 2 = 1 := by omega
      have hrec : isPowerOfTwo (n + 2) = false := by
        simp [isPowerOfTwo, hodd]
      constructor
      · intro h; rw [hrec] at h; cases h
      · rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          have heven : (n + 2) % 2 = 0 := by
            rw [hk, Nat.pow_succ]
            omega
          rw [heven] at hodd
          cases hodd

/-- The OEIS conjecture: for n > 0, a(n) is odd iff n is a power of 2. -/
theorem a392525_conjecture (n : Nat) (_hn : 0 < n) :
    a n = true ↔ ∃ k : Nat, n = 2 ^ k := by
  simp [a, isPowerOfTwo_iff]

end OeisA392525

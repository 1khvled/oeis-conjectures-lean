/-!
# A380710: parity support is zero and the powers of two

The generating function satisfies

  A(x) = 1 + x*A(x)*abs(1/A(x)^2),

where `abs` is coefficientwise. Reducing modulo 2 gives

  A(x)^2 = A(x) + x.

Frobenius turns the left side into `A(x^2)`, so the coefficients obey
`a(0)=a(1)=1`, `a(n)=a(n/2)` for positive even `n`, and `a(n)=0`
for odd `n > 1`. Strong induction identifies the support as
`{0} union {2^k : k >= 0}`.

This development uses only Lean 4 core.
-/

namespace OeisA380710

/-- Divisibility by two, stated in core-Lean form. -/
def Even (n : Nat) : Prop := n % 2 = 0

instance (n : Nat) : Decidable (Even n) :=
  inferInstanceAs (Decidable (n % 2 = 0))

/-- Coefficients of `A(x)` modulo 2, represented as booleans. -/
def a : Nat → Bool
  | 0 => true
  | 1 => true
  | n + 2 => if Even (n + 2) then a ((n + 2) / 2) else false

/-- The support predicate: zero or a power of two. -/
def PowerTwoOrZero (n : Nat) : Prop := n = 0 ∨ ∃ k : Nat, n = 2 ^ k

/-- Main parity theorem. -/
theorem a_eq_true_iff (n : Nat) : a n = true ↔ PowerTwoOrZero n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero =>
    constructor
    · intro _; exact Or.inl rfl
    · intro _; simp [a]
  | succ m =>
    cases m with
    | zero =>
      constructor
      · intro _; exact Or.inr ⟨0, by decide⟩
      · intro _; simp [a]
    | succ m =>
      rw [a]
      by_cases hm : Even (m + 2)
      · rw [ite_eq_left hm]
        have hmr : m + 2 = 2 * ((m + 2) / 2) := by
          have h := Nat.mod_add_div (m + 2) 2
          unfold Even at hm
          omega
        have ih' := ih ((m + 2) / 2) (by omega)
        constructor
        · intro h
          rcases ih'.mp h with hz | ⟨k, hk⟩
          · omega
          · right
            refine ⟨k + 1, ?_⟩
            rw [hmr, hk, Nat.pow_succ]
            omega
        · rintro (hz | ⟨k, hk⟩)
          · have hk0 : m + 2 = 0 := by omega
            omega
          · apply ih'.mpr
            cases k with
            | zero => omega
            | succ k =>
              right
              refine ⟨k, ?_⟩
              rw [hmr, Nat.pow_succ] at hk
              omega
      · rw [ite_eq_right hm]
        constructor
        · intro h
          exact (Bool.false_ne_true h).elim
        · rintro (hz | ⟨k, hk⟩)
          · omega
          · cases k with
            | zero => omega
            | succ k =>
              have he : Even (m + 2) := by
                unfold Even
                have hd : 2 ∣ m + 2 := by
                  refine ⟨2 ^ k, ?_⟩
                  rw [hk, Nat.pow_succ]
                  omega
                exact Nat.mod_eq_zero_of_dvd hd
              exact (hm he).elim

/-- The OEIS parity conjecture. -/
theorem a380710_conjecture (n : Nat) : a n = true ↔ n = 0 ∨ ∃ k : Nat, n = 2 ^ k :=
  a_eq_true_iff n

end OeisA380710

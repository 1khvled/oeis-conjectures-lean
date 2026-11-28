/-!
# A397356: parity support is 2^k - 1

The generating function satisfies

  [x^n] 1/A(x)^(n^2) = [x^n] 1/A(x)^(n^2-1) for n > 1, with A(0)=A'(0)=1.

Let B=1/A. The condition gives b_n = [x^n]B_{<n}^(n^2-1) - [x^n]B_{<n}^(n^2).
Modulo 2 this yields A(x)=1+x*A(x)^2 in F2[[x]], hence a(0)=a(1)=1,
a(2k)=0 for k>=1, and a(2k+1)=a(k), giving support at 2^k-1.

This development uses only Lean 4 core.
-/

namespace OeisA397356

/-- Divisibility by two, stated in core-Lean form. -/
def Even (n : Nat) : Prop := n % 2 = 0

instance (n : Nat) : Decidable (Even n) :=
  inferInstanceAs (Decidable (n % 2 = 0))

/-- Coefficients of `A(x)` modulo 2, represented as booleans. -/
def a : Nat → Bool
  | 0 => true
  | 1 => true
  | n + 2 => if Even (n + 2) then false else a ((n + 1) / 2)

/-- Support predicate: n+1 is a power of two. -/
def IsPredPowTwo (n : Nat) : Prop := ∃ k : Nat, n + 1 = 2 ^ k

/-- Main parity theorem. -/
theorem a_eq_true_iff (n : Nat) : a n = true ↔ IsPredPowTwo n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero =>
    constructor
    · intro _; exact ⟨0, by decide⟩
    · intro _; simp [a]
  | succ m =>
    cases m with
    | zero =>
      constructor
      · intro _; exact ⟨1, by decide⟩
      · intro _; simp [a]
    | succ m =>
      rw [a]
      by_cases hm : Even (m + 2)
      · rw [if_pos hm]
        constructor
        · intro h; exact (Bool.false_ne_true h).elim
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            -- hk : m + 2 + 1 = 2^(k+1), so m+2 is odd, contradicting hm
            have hodd : (m + 2) % 2 = 1 := by
              have hk2 : m + 2 + 1 = 2 ^ (k + 1) := hk
              have : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [Nat.pow_succ]; omega⟩
              omega
            unfold Even at hm
            omega
      · rw [if_neg hm]
        have ih' := ih ((m + 1) / 2) (by omega)
        constructor
        · intro h
          rcases ih'.mp h with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          -- (m+1)/2 + 1 = 2^k => m+2+1 = 2^(k+1)
          have hodd : (m + 2) % 2 = 1 := by
            unfold Even at hm
            omega
          have hmr : m + 2 = 2 * ((m + 1) / 2) + 1 := by omega
          rw [hmr]
          omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            apply ih'.mpr
            refine ⟨k, ?_⟩
            have hodd : (m + 2) % 2 = 1 := by
              unfold Even at hm
              omega
            have hmr : m + 2 = 2 * ((m + 1) / 2) + 1 := by omega
            rw [hmr, Nat.pow_succ] at hk
            omega

/-- The OEIS parity conjecture. -/
theorem a397356_conjecture (n : Nat) : a n = true ↔ ∃ k : Nat, n + 1 = 2 ^ k :=
  a_eq_true_iff n

end OeisA397356

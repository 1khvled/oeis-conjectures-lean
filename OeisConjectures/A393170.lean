/-!
# A393170: parity support is zero and the powers of two

The generating function satisfies

  [x^n] 1/(A(x) - n*x) = 0  for n >= 1.

Formula (2): [x^n] 1/A(x) = -Sum_{k=1..n} n^k * [x^(n-k)] 1/A(x)^(k+1).
Modulo 2, n^k ≡ n (mod 2) for k>=1, so even n give b_n ≡ 0 and odd n give
b_n ≡ sum_{k>=1} [x^(n-k)] B^(k+1). This yields B(x)=1+x*B(x)^2 in F2[[x]],
hence A(x)^2+A(x)+x=0 and the power-of-two support.

This development uses only Lean 4 core.
-/

namespace OeisA393170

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
      · rw [if_pos hm]
        have ih' := ih ((m + 2) / 2) (by omega)
        constructor
        · intro h
          rcases ih'.mp h with hz | ⟨k, hk⟩
          · omega
          · right
            refine ⟨k + 1, ?_⟩
            have hmr : m + 2 = 2 * ((m + 2) / 2) := by
              have h := Nat.mod_add_div (m + 2) 2
              unfold Even at hm
              omega
            rw [hmr, hk, Nat.pow_succ]
            omega
        · rintro (hz | ⟨k, hk⟩)
          · omega
          · apply ih'.mpr
            cases k with
            | zero => omega
            | succ k =>
              right
              refine ⟨k, ?_⟩
              have hmr : m + 2 = 2 * ((m + 2) / 2) := by
                have h := Nat.mod_add_div (m + 2) 2
                unfold Even at hm
                omega
              rw [hmr, Nat.pow_succ] at hk
              omega
      · rw [if_neg hm]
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
theorem a393170_conjecture (n : Nat) (hn : 0 < n) : a n = true ↔ ∃ k : Nat, n = 2 ^ k := by
  have h := a_eq_true_iff n
  constructor
  · intro ha
    rcases h.mp ha with rfl | hk
    · omega
    · exact hk
  · intro hk
    exact h.mpr (Or.inr hk)

end OeisA393170

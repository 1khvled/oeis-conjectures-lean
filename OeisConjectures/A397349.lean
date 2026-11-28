/-!
# A397349: parity support is zero and the powers of two

The L.g.f. satisfies

  Sum_{n>=1} a(n)*x^n/n = log(1+x + Sum_{n>=2} 3*n/(3*n^2-1) * a(n)*x^n).

The exponential-derivative recurrence gives, modulo 2, A(x)^2+A(x)+x=0
in F2[[x]], hence the power-of-two support.

This development uses only Lean 4 core.
-/

namespace OeisA397349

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
theorem a397349_conjecture (n : Nat) (hn : 0 < n) : a n = true ↔ ∃ k : Nat, n = 2 ^ k := by
  have h := a_eq_true_iff n
  constructor
  · intro ha
    rcases h.mp ha with rfl | hk
    · omega
    · exact hk
  · intro hk
    exact h.mpr (Or.inr hk)

end OeisA397349

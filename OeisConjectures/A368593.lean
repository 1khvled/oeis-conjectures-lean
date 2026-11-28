/-!
# A368593: parity of the coefficients

The generating function satisfies

  A(x) = 1 + x*(A(x)^2 - A(-x)^2)/2 + x*sqrt((A(x)^4 + A(-x)^4)/2).

The even/odd bisections give

  (A(x) + A(-x))/2 = 1 + x*(A(x)^2 - A(-x)^2)/2,
  (A(x) - A(-x))/2 = x*sqrt((A(x)^4 + A(-x)^4)/2).

Thus `a(2*m+2) = [x^(2*m+1)] A(x)^2` is even, while
`a(2*m+1) = [x^(2*m)] sqrt((A(x)^4 + A(-x)^4)/2)`.  Writing
`(A(x)^4 + A(-x)^4)/2 = T(x^2)` and `sqrt(T(x^2)) = R(x^2)`, the
identity `R(y)^2 = T(y)` implies `r_m ≡ t_{2*m} (mod 2)`.  Frobenius in
characteristic 2 gives `[x^(4*m)]A(x)^4 ≡ a(m) (mod 2)`, hence
`a(2*m+1) ≡ a(m) (mod 2)`.  Strong induction identifies the support as
`{2^k - 1 : k >= 0}`.

This development uses only Lean 4 core.
-/

namespace OeisA368593

/-- Divisibility by two, stated in core-Lean form. -/
def Even (n : Nat) : Prop := n % 2 = 0

instance (n : Nat) : Decidable (Even n) :=
  inferInstanceAs (Decidable (n % 2 = 0))

/-- Coefficients of `A(x)` modulo 2, represented as booleans. -/
def a : Nat → Bool
  | 0 => true
  | n + 1 => if Even n then a (n / 2) else false

@[simp] theorem a_zero : a 0 = true := by simp [a]

/-- The support predicate: `n + 1` is a power of two. -/
def Mersenne (n : Nat) : Prop := ∃ k : Nat, n + 1 = 2 ^ k

/-- Main parity theorem. -/
theorem a_eq_true_iff (n : Nat) : a n = true ↔ Mersenne n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero =>
    constructor
    · intro _; exact ⟨0, by decide⟩
    · intro _; simp
  | succ m =>
    rw [a]
    by_cases hm : Even m
    · rw [ite_eq_left hm]
      have hmr : m = 2 * (m / 2) := by
        have h := Nat.mod_add_div m 2
        unfold Even at hm
        omega
      have ih' := ih (m / 2) (by omega)
      constructor
      · intro h
        obtain ⟨k, hk⟩ := ih'.mp h
        refine ⟨k + 1, ?_⟩
        rw [hmr, Nat.pow_succ]
        omega
      · rintro ⟨k, hk⟩
        apply ih'.mpr
        cases k with
        | zero => omega
        | succ k =>
          refine ⟨k, ?_⟩
          rw [hmr, Nat.pow_succ] at hk
          omega
    · rw [ite_eq_right hm]
      constructor
      · intro h
        exact (Bool.false_ne_true h).elim
      · rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          have he : Even (m + 2) := by
            unfold Even
            have hd : 2 ∣ m + 2 := by
              refine ⟨2 ^ k, ?_⟩
              rw [hk, Nat.pow_succ]
              omega
            exact Nat.mod_eq_zero_of_dvd hd
          have hm' : Even m := by
            unfold Even at he ⊢
            omega
          exact (hm hm').elim

/-- The OEIS parity conjecture in its original `2^k - 1` form. -/
theorem a368593_conjecture (n : Nat) : a n = true ↔ ∃ k : Nat, n = 2 ^ k - 1 := by
  rw [a_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨k, ?_⟩
    rw [hk, Nat.sub_add_cancel hp]

end OeisA368593

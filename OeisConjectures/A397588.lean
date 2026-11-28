/-!
# A397588: parity of the coefficients

The e.g.f.-like ordinary generating function satisfies

  A(x) = x + (x*A(x)^2)'

with `a(1)=1` and `a(n) = (n+1) * sum_{k=1}^{n-1} a(k)*a(n-k)` for `n >= 2`.

Modulo 2, when `n = 2*m + 1 >= 3` the convolution sum is even by pairing
`k` with `n-k`, so `a(n)` is even.  When `n = 2*m`, the pairing leaves
`a(m)^2`, hence `a(2*m) ≡ a(m) (mod 2)`.  Therefore `a(n)` is odd iff
`n` is a power of two.

This development uses only Lean 4 core.
-/

namespace OeisA397588

/-- Divisibility by two, stated in core-Lean form. -/
def Even (n : Nat) : Prop := n % 2 = 0

instance (n : Nat) : Decidable (Even n) :=
  inferInstanceAs (Decidable (n % 2 = 0))

/-- Parity of A397588 coefficients, indexed by `n >= 1` (with `a 0 = false`). -/
def a : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 =>
    if Even (n + 2) then a ((n + 2) / 2) else false

@[simp] theorem a_zero : a 0 = false := by simp [a]
@[simp] theorem a_one : a 1 = true := by simp [a]

/-- The support predicate: `n` is a positive power-of-two. -/
def IsPowTwo (n : Nat) : Prop := ∃ k : Nat, n = 2 ^ k

/-- Main parity theorem. -/
theorem a_eq_true_iff (n : Nat) (hn : 0 < n) : a n = true ↔ IsPowTwo n := by
  revert hn
  refine Nat.strongRecOn n ?_
  intro n ih hn
  match n with
  | 0 => omega
  | 1 =>
    constructor
    · intro _; exact ⟨0, by decide⟩
    · intro _; simp [a]
  | k + 2 =>
    have ha : a (k + 2) = if Even (k + 2) then a ((k + 2) / 2) else false := by simp [a]
    rw [ha]
    by_cases he : Even (k + 2)
    · rw [ite_eq_left he]
      have h2 : k + 2 = 2 * ((k + 2) / 2) := by
        have h := Nat.mod_add_div (k + 2) 2
        unfold Even at he
        omega
      have hpos : 0 < (k + 2) / 2 := by omega
      have ih' := ih ((k + 2) / 2) (by omega) hpos
      constructor
      · intro h
        obtain ⟨j, hj⟩ := ih'.mp h
        refine ⟨j + 1, ?_⟩
        rw [h2, hj, Nat.pow_succ]
        omega
      · rintro ⟨j, hj⟩
        cases j with
        | zero => omega
        | succ j =>
          apply ih'.mpr
          refine ⟨j, ?_⟩
          rw [h2, Nat.pow_succ] at hj
          omega
    · rw [ite_eq_right he]
      constructor
      · intro h
        exact (Bool.false_ne_true h).elim
      · rintro ⟨j, hj⟩
        cases j with
        | zero => omega
        | succ j =>
          have h2k : Even (k + 2) := by
            unfold Even
            have hd : 2 ∣ k + 2 := by
              refine ⟨2 ^ j, ?_⟩
              rw [hj, Nat.pow_succ]
              omega
            exact Nat.mod_eq_zero_of_dvd hd
          exact (he h2k).elim

/-- The OEIS parity conjecture: `a(n)` is odd iff `n` is a power of two. -/
theorem a397588_conjecture (n : Nat) (hn : 0 < n) : a n = true ↔ ∃ k : Nat, n = 2 ^ k :=
  a_eq_true_iff n hn

end OeisA397588

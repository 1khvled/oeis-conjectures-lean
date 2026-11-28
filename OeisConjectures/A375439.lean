/-!
# A375439: parity of the coefficients

The generating function satisfies

  A(x) = x + x^2 + (2*A(x)^3 + A(x^3)) / 3.

Rearranging and reducing modulo 2 gives

  A(x) + A(x^3) ≡ x + x^2 (mod 2),

so `a(1)=a(2)=1`, `a(n) ≡ a(n/3) (mod 2)` when `3 ∣ n`, and `a(n) ≡ 0 (mod 2)`
otherwise.  Therefore the odd support is `{3^k, 2*3^k : k >= 0}`.

This development uses only Lean 4 core.
-/

namespace OeisA375439

/-- Parity of A375439 coefficients, indexed by `n`. -/
def a : Nat → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | n + 3 =>
    if (n + 3) % 3 == 0 then a ((n + 3) / 3) else false

@[simp] theorem a_zero : a 0 = false := by simp [a]
@[simp] theorem a_one : a 1 = true := by simp [a]
@[simp] theorem a_two : a 2 = true := by simp [a]

/-- The support predicate: `n = 3^k` or `n = 2*3^k`. -/
def PowThreeOrDouble (n : Nat) : Prop := ∃ k : Nat, n = 3 ^ k ∨ n = 2 * 3 ^ k

private theorem three_dvd_iff_mod (n : Nat) : 3 ∣ n ↔ n % 3 = 0 :=
  ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

/-- Main parity theorem. -/
theorem a_eq_true_iff (n : Nat) (hn : 0 < n) : a n = true ↔ PowThreeOrDouble n := by
  revert hn
  refine Nat.strongRecOn n ?_
  intro n ih hn
  match n with
  | 0 => omega
  | 1 =>
    constructor
    · intro _; exact ⟨0, Or.inl (by decide)⟩
    · intro _; simp [a]
  | 2 =>
    constructor
    · intro _; exact ⟨0, Or.inr (by decide)⟩
    · intro _; simp [a]
  | k + 3 =>
    have ha : a (k + 3) = if (k + 3) % 3 == 0 then a ((k + 3) / 3) else false := by simp [a]
    rw [ha]
    by_cases h3 : (k + 3) % 3 = 0
    · have h3t : ((k + 3) % 3 == 0) = true := by simpa using h3
      rw [h3t]; simp only [ite_true]
      have hpos : 0 < (k + 3) / 3 := by omega
      have ih' := ih ((k + 3) / 3) (by omega) hpos
      constructor
      · intro h
        obtain ⟨j, hj⟩ := ih'.mp h
        refine ⟨j + 1, ?_⟩
        have hmul : k + 3 = 3 * ((k + 3) / 3) := by
          have h := Nat.mod_add_div (k + 3) 3
          omega
        rcases hj with hj | hj
        · left; rw [hmul, hj, Nat.pow_succ]; omega
        · right; rw [hmul, hj, Nat.pow_succ]; omega
      · rintro ⟨j, hj⟩
        cases j with
        | zero =>
          rcases hj with hj | hj <;> omega
        | succ j =>
          apply ih'.mpr
          refine ⟨j, ?_⟩
          have hmul : k + 3 = 3 * ((k + 3) / 3) := by
            have h := Nat.mod_add_div (k + 3) 3
            omega
          rcases hj with hj | hj
          · left
            rw [hj, Nat.pow_succ] at hmul
            omega
          · right
            rw [hj, Nat.pow_succ] at hmul
            omega
    · have h3f : ((k + 3) % 3 == 0) = false := by
        cases h : (k + 3) % 3 == 0 <;> simp_all
      rw [h3f]; simp only [ite_false, Bool.false_eq_true]
      constructor
      · intro h; cases h
      · rintro ⟨j, hj⟩
        cases j with
        | zero =>
          rcases hj with hj | hj <;> omega
        | succ j =>
          rcases hj with hj | hj
          · have : (k + 3) % 3 = 0 := by rw [hj, Nat.pow_succ]; simp [Nat.mul_mod]
            exact (h3 this).elim
          · have : (k + 3) % 3 = 0 := by rw [hj, Nat.pow_succ]; simp [Nat.mul_mod]
            exact (h3 this).elim

/-- OEIS parity conjecture for A375439. -/
theorem a375439_conjecture (n : Nat) (hn : 0 < n) :
    a n = true ↔ ∃ k : Nat, n = 3 ^ k ∨ n = 2 * 3 ^ k :=
  a_eq_true_iff n hn

end OeisA375439

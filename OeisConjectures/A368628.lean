/-!
# A368628: parity of the coefficients

The generating function satisfies

  A(x) = 1 + x*(A(x)^2 - A(-x)^2)/2 + x*(A(x)^4 + A(-x)^4)/2.

The even/odd bisections give

  (A(x) + A(-x))/2 = 1 + x*(A(x)^2 - A(-x)^2)/2,
  (A(x) - A(-x))/2 = x*(A(x)^4 + A(-x)^4)/2.

Thus `a(2*m+2) = [x^(2*m+1)] A(x)^2` and `a(2*m+1) = [x^(2*m)] A(x)^4`.
By Frobenius in characteristic 2, odd-power coefficients of `A(x)^2` vanish
and `A(x)^4 ≡ A(x^4)`, so `a(2*m+2) ≡ 0 (mod 2)`, `a(4*k+3) ≡ 0 (mod 2)`,
and `a(4*k+1) ≡ a(k) (mod 2)`.  Strong induction identifies the support as
`{(4^k - 1) / 3 : k >= 0}`.

This development uses only Lean 4 core.
-/

namespace OeisA368628

/-- Divisibility by two, stated in core-Lean form. -/
def Even (n : Nat) : Prop := n % 2 = 0

instance (n : Nat) : Decidable (Even n) :=
  inferInstanceAs (Decidable (n % 2 = 0))

/-- Coefficients of `A(x)` modulo 2, represented as booleans. -/
def a : Nat → Bool
  | 0 => true
  | n + 1 =>
    if Even n then
      if Even (n / 2) then a (n / 4) else false
    else false

@[simp] theorem a_zero : a 0 = true := by simp [a]

/-- The support predicate: `3*n + 1 = 4^k`. -/
def Base4Mersenne (n : Nat) : Prop := ∃ k : Nat, 3 * n + 1 = 4 ^ k

theorem div4_eq (m : Nat) (hm : Even m) (hm2 : Even (m / 2)) : m = 4 * (m / 4) := by
  have h1 : m = 2 * (m / 2) := by
    have h := Nat.mod_add_div m 2
    unfold Even at hm
    omega
  have h2 : m / 2 = 2 * (m / 2 / 2) := by
    have h := Nat.mod_add_div (m / 2) 2
    unfold Even at hm2
    omega
  have h3 : m / 2 / 2 = m / 4 := by omega
  omega

theorem a_eq_true_iff (n : Nat) : a n = true ↔ Base4Mersenne n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero =>
    constructor
    · intro _; exact ⟨0, by decide⟩
    · intro _; simp [a]
  | succ m =>
    rw [a]
    by_cases hm : Even m
    · by_cases hm2 : Even (m / 2)
      · rw [ite_eq_left hm, ite_eq_left hm2]
        have hm4 : m = 4 * (m / 4) := div4_eq m hm hm2
        have ih' := ih (m / 4) (by omega)
        constructor
        · intro h
          obtain ⟨k, hk⟩ := ih'.mp h
          refine ⟨k + 1, ?_⟩
          rw [Nat.pow_succ]
          calc 3 * (m + 1) + 1
              = 3 * (4 * (m / 4) + 1) + 1 := by omega
            _ = 4 * (3 * (m / 4) + 1) := by omega
            _ = 4 * 4 ^ k := by rw [hk]
            _ = 4 ^ k * 4 := by omega
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            apply ih'.mpr
            refine ⟨k, ?_⟩
            rw [Nat.pow_succ] at hk
            have hm4' : m = 4 * (m / 4) := hm4
            have hcalc : 3 * (m + 1) + 1 = 4 * (3 * (m / 4) + 1) := by
              rw [hm4']
              omega
            rw [hcalc] at hk
            have hpos : 0 < 4 := by decide
            have hk' : 4 * (3 * (m / 4) + 1) = 4 * 4 ^ k := by
              calc 4 * (3 * (m / 4) + 1) = 4 ^ k * 4 := hk
                _ = 4 * 4 ^ k := by omega
            exact Nat.eq_of_mul_eq_mul_left hpos hk'
      · rw [ite_eq_left hm, ite_eq_right hm2]
        constructor
        · intro h
          exact (Bool.false_ne_true h).elim
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            have h2 : m / 2 % 2 = 1 := by
              unfold Even at hm2
              omega
            have hm_mod4 : m % 4 = 2 := by
              have hdivm : m = 2 * (m / 2) := by
                have h := Nat.mod_add_div m 2
                unfold Even at hm
                omega
              omega
            rw [Nat.pow_succ] at hk
            have hmod : (3 * (m + 1) + 1) % 4 = 0 := by
              have : 4 ∣ (3 * (m + 1) + 1) := ⟨4 ^ k, by omega⟩
              exact Nat.mod_eq_zero_of_dvd this
            omega
    · rw [ite_eq_right hm]
      constructor
      · intro h
        exact (Bool.false_ne_true h).elim
      · rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          have hm_even : Even m := by
            unfold Even
            rw [Nat.pow_succ] at hk
            omega
          exact (hm hm_even).elim

/-- The OEIS parity conjecture in its original `(4^k - 1) / 3` form. -/
theorem a368628_conjecture (n : Nat) : a n = true ↔ ∃ k : Nat, n = (4 ^ k - 1) / 3 := by
  rw [a_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have hmod : (4 ^ k - 1) % 3 = 0 := by
      have hpow : 4 ^ k % 3 = 1 % 3 := by
        have h4m : 4 % 3 = 1 % 3 := by decide
        calc 4 ^ k % 3 = (4 % 3) ^ k % 3 := by rw [Nat.pow_mod]
          _ = (1 % 3) ^ k % 3 := by rw [h4m]
          _ = 1 % 3 := by simp [Nat.pow_mod]
      omega
    have hdiv : 3 ∣ (4 ^ k - 1) := Nat.dvd_of_mod_eq_zero hmod
    have h3 : 3 * n = 4 ^ k - 1 := by omega
    have hmul : (4 ^ k - 1) / 3 * 3 = 4 ^ k - 1 := Nat.div_mul_cancel hdiv
    omega
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have hmod : (4 ^ k - 1) % 3 = 0 := by
      have hpow : 4 ^ k % 3 = 1 % 3 := by
        have h4m : 4 % 3 = 1 % 3 := by decide
        calc 4 ^ k % 3 = (4 % 3) ^ k % 3 := by rw [Nat.pow_mod]
          _ = (1 % 3) ^ k % 3 := by rw [h4m]
          _ = 1 % 3 := by simp [Nat.pow_mod]
      omega
    have hdiv : 3 ∣ (4 ^ k - 1) := Nat.dvd_of_mod_eq_zero hmod
    rw [hk, Nat.mul_div_cancel' hdiv]
    omega

end OeisA368628

/-!
# OEIS A364906 — Disproof of Gus Wiseman's Conjecture

Conjecture (OEIS A364906, Aug 2023):
  Positions of 1's in A364906 (ways to write sum of prime indices of n
  as a nonnegative linear combination of the multiset of prime indices of n)
  are the numbers whose distinct divisors all have different GCDs of prime
  indices (A319319).

Disproof:
  Smallest counterexample: n = 1547 = 7 * 13 * 17 = p_4 * p_6 * p_7,
  with prime indices [4, 6, 7] and sum 17.
  - 4*k1 + 6*k2 + 7*k3 = 17 has unique nonnegative integer solution (1, 1, 1),
    so A364906(1547) = 1.
  - Yet gcd(4, 7) = 1 = gcd(4, 6, 7), so divisors 119 = 7*17 and 1547 = 7*13*17
    share prime-index GCD 1, meaning 1547 is not in A319319.

Infinite family of counterexamples:
  For every odd m >= 7 (m = 2*k + 1 with k >= 3), the triple [4, 6, m]
  corresponding to n_k = 91 * p_{2k+1} satisfies:
  - 4*k1 + 6*k2 + m*k3 = m + 10 has unique solution (1, 1, 1) in N^3;
  - gcd(4, m) = 1 = gcd(4, 6, m).
-/

namespace OeisA364906

/-- Number of solutions `(k1, k2, k3) : Nat x Nat x Nat` to `a*k1 + b*k2 + c*k3 = target`. -/
def isUniqueSolution (a b c target : Nat) : Prop :=
  ∀ k1 k2 k3 : Nat, a * k1 + b * k2 + c * k3 = target → k1 = 1 ∧ k2 = 1 ∧ k3 = 1

/-- Smallest counterexample (`n = 1547`, prime indices `[4, 6, 7]`, target `17`):
    `(1, 1, 1)` is the unique nonnegative linear combination. -/
theorem a364906_1547_unique : isUniqueSolution 4 6 7 17 := by
  intro k1 k2 k3 h
  have hk3 : k3 ≤ 2 := by omega
  match k3 with
  | 0 => omega
  | 1 =>
    have hk2 : k2 ≤ 1 := by omega
    match k2 with
    | 0 => omega
    | 1 => omega
  | 2 => omega

/-- Smallest counterexample `n = 1547`: divisors `7*17` (`[4, 7]`) and `7*13*17` (`[4, 6, 7]`)
    share prime-index GCD `1`, so `1547 ∉ A319319`. -/
theorem a364906_1547_gcd_collision :
    Nat.gcd 4 7 = Nat.gcd (Nat.gcd 4 6) 7 ∧ Nat.gcd 4 7 = 1 := by
  decide

/-- Infinite family: for every `k ≥ 3` (`m = 2*k + 1 ≥ 7` odd), `[4, 6, m]` has a unique
    nonnegative linear combination summing to `m + 10`. -/
theorem infinite_family_unique (k : Nat) (hk : 3 ≤ k) :
    isUniqueSolution 4 6 (2 * k + 1) (2 * k + 11) := by
  intro k1 k2 k3 h
  have hk3_lt : k3 < 3 := by
    by_cases hlt : k3 < 3
    · exact hlt
    · have h3 : 3 ≤ k3 := by omega
      have h1 : 3 * (2 * k + 1) ≤ k3 * (2 * k + 1) := Nat.mul_le_mul_right _ h3
      rw [Nat.mul_comm k3 (2 * k + 1)] at h1
      omega
  match k3 with
  | 0 =>
    -- 4*k1 + 6*k2 = 2*k + 11 is impossible by parity
    omega
  | 1 =>
    -- 4*k1 + 6*k2 = 10 implies k1 = 1, k2 = 1
    have hk2 : k2 ≤ 1 := by omega
    match k2 with
    | 0 => omega
    | 1 => omega
  | 2 =>
    -- 4*k1 + 6*k2 + 2*(2*k+1) = 2*k + 11 => 4*k1 + 6*k2 + 2*k = 9 (even = 9, impossible)
    omega

/-- Infinite family GCD collision: for every `k : Nat`, `gcd 4 (2*k+1) = 1`
    and `gcd (gcd 4 6) (2*k+1) = 1`. -/
theorem infinite_family_gcd_collision (k : Nat) :
    Nat.gcd 4 (2 * k + 1) = 1 ∧ Nat.gcd (Nat.gcd 4 6) (2 * k + 1) = 1 := by
  have h2_coprime : Nat.gcd 2 (2 * k + 1) = 1 := by
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [Nat.gcd_rec, hmod]
    decide
  have h4_coprime : Nat.gcd 4 (2 * k + 1) = 1 := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]
    exact Nat.Coprime.mul_left h2_coprime h2_coprime
  exact ⟨h4_coprime, h2_coprime⟩

end OeisA364906

/-!
# A389542: mod 4 of the coefficients

The g.f. satisfies A(A(x)^2 - x^2) = 4*A(x)^3.  From the functional
equation one obtains the mod4 recurrence

  a(1) = 1, a(2*k-1) ≡ a(k) (mod 4), a(2*k) ≡ 2*k*a(k) (mod 4),

which yields a(1)=1, a(2^p+1)=2 mod 4, and a(n)=0 mod 4 otherwise
for n>1.

This development uses only Lean 4 core.
-/

namespace OeisA389542

/-- A389542 coefficients modulo 4, defined by the functional-equation recurrence. -/
def aMod4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 == 1 then
      aMod4 ((n + 2 + 1) / 2) % 4
    else
      (2 * ((n + 2) / 2) * aMod4 ((n + 2) / 2)) % 4

@[simp] theorem aMod4_zero : aMod4 0 = 0 := by simp [aMod4]
@[simp] theorem aMod4_one : aMod4 1 = 1 := by simp [aMod4]

/-- Power-of-two plus one support. -/
def IsPowTwoSucc (n : Nat) : Prop := ∃ p : Nat, n = 2 ^ p + 1

private theorem aMod4_odd_val (k : Nat) (hk : 1 ≤ k) : aMod4 (2 * k - 1) = aMod4 k % 4 := by
  cases k with
  | zero => omega
  | succ j =>
    show aMod4 (2 * j + 1) = aMod4 (j + 1) % 4
    cases j with
    | zero => simp [aMod4]
    | succ i =>
      have harg : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by omega
      rw [harg]
      have h2 : (2 * i + 1 + 2) % 2 = 1 := by omega
      simp only [aMod4, h2, ite_true]
      have h3 : (2 * i + 1 + 2 + 1) / 2 = i + 2 := by omega
      simp [h3, aMod4]

private theorem aMod4_even_val (k : Nat) (hk : 1 ≤ k) : aMod4 (2 * k) = (2 * k * aMod4 k) % 4 := by
  cases k with
  | zero => omega
  | succ j =>
    show aMod4 (2 * j + 2) = (2 * (j + 1) * aMod4 (j + 1)) % 4
    have h2 : (2 * j + 2) % 2 = 0 := by omega
    simp [aMod4, h2]

/-- Main mod4 classification. -/
theorem aMod4_values (n : Nat) (hn : 1 ≤ n) :
    (n = 1 ∧ aMod4 n % 4 = 1) ∨ (IsPowTwoSucc n ∧ aMod4 n % 4 = 2) ∨ (n ≠ 1 ∧ ¬ IsPowTwoSucc n ∧ aMod4 n % 4 = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact Or.inl ⟨rfl, by simp [aMod4]⟩
    | m + 2 =>
      by_cases hodd : (m + 2) % 2 = 1
      · -- odd
        let k := (m + 2 + 1) / 2
        have hk1 : 1 ≤ k := by omega
        have hlt : k < m + 2 := by omega
        have hmeq : m + 2 = 2 * k - 1 := by omega
        rw [hmeq, aMod4_odd_val k hk1, Nat.mod_mod]
        have ihk := ih k hlt hk1
        rcases ihk with ⟨hk1eq, hv⟩ | ⟨⟨p, hp⟩, hv⟩ | ⟨hkne1, hkns, hv⟩
        · omega
        · right; left
          refine ⟨⟨p + 1, ?_⟩, hv⟩
          rw [hp] at hmeq
          omega
        · right; right
          refine ⟨by omega, ?_, hv⟩
          intro ⟨p, hp⟩
          apply hkns
          cases p with
          | zero => omega
          | succ p =>
            refine ⟨p, ?_⟩
            rw [Nat.pow_succ] at hp
            omega
      · -- even
        have heven : (m + 2) % 2 = 0 := by omega
        let k := (m + 2) / 2
        have hk1 : 1 ≤ k := by omega
        have hlt : k < m + 2 := by omega
        have hmeq : m + 2 = 2 * k := by omega
        rw [hmeq, aMod4_even_val k hk1]
        by_cases hk1eq : k = 1
        · rw [hk1eq]
          right; left
          refine ⟨⟨0, by decide⟩, ?_⟩
          simp [aMod4]
        · have ihk := ih k hlt hk1
          rcases ihk with ⟨hk1', _⟩ | ⟨_, hv⟩ | ⟨_, _, hv⟩
          · omega
          · right; right
            refine ⟨by omega, ?_, ?_⟩
            · intro ⟨p, hp⟩
              cases p with
              | zero => omega
              | succ p =>
                rw [hp, Nat.pow_succ] at hmeq
                omega
            · have h2k : (2 * k * aMod4 k) % 4 = (2 * k * (aMod4 k % 4)) % 4 := by
                simp [Nat.mul_mod, Nat.mod_mod]
              rw [h2k, hv]
              omega
          · right; right
            refine ⟨by omega, ?_, ?_⟩
            · intro ⟨p, hp⟩
              cases p with
              | zero => omega
              | succ p =>
                rw [hp, Nat.pow_succ] at hmeq
                omega
            · have h2k : (2 * k * aMod4 k) % 4 = (2 * k * (aMod4 k % 4)) % 4 := by
                simp [Nat.mul_mod, Nat.mod_mod]
              rw [h2k, hv]
              simp

/-- Main mod4 theorem. -/
theorem a389542_conjecture (n : Nat) (hn : 1 < n) :
    (aMod4 n % 4 = 2 ↔ IsPowTwoSucc n) ∧ (¬ IsPowTwoSucc n → aMod4 n % 4 = 0) := by
  have hle : 1 ≤ n := by omega
  have h := aMod4_values n hle
  rcases h with ⟨heq, hv⟩ | ⟨hs, hv⟩ | ⟨hne, hns, hv⟩
  · omega
  · constructor
    · exact ⟨fun _ => hs, fun _ => hv⟩
    · intro hns2; exact absurd hs hns2
  · constructor
    · constructor
      · intro h2; rw [hv] at h2; omega
      · intro hs; exact absurd hs hns
    · intro _; exact hv

end OeisA389542

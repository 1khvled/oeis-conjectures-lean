/-!
# A368635: parity of coefficients

The generating function satisfies

  A(x) = 1 + 3*x*A(x)^2 - 2*x*A(-x)^2
       = 1 + x*(A(x)^2 + A(-x)^2)/2 + 5*x*(A(x)^2 - A(-x)^2)/2.

Writing even/odd bisections, the even bisection is

  (A(x) + A(-x))/2 = 1 + 5*x*(A(x)^2 - A(-x)^2)/2

so every coefficient at a positive even degree is even.  The odd
bisection satisfies

  (A(x) - A(-x))/2 = x*(A(x)^2 + A(-x)^2)/2,

and modulo 2 this gives the Catalan convolution on the odd-indexed
coefficients: with `b(m) = a(2*m+1) mod 2`,

  b(0) = 1,  b(m+1) = sum_{i+j=m} b(i)*b(j) (mod 2).

In characteristic 2 the unique fixed point is `1 + x*B(x)^2 = B(x)`,
whose support is `{2^k - 1}`.  Hence `a(n)` is odd exactly when
`n = 2^k - 1` for some `k >= 0`.

This development uses only Lean 4 core.
-/

namespace OeisA368635

/-- Divisibility by two, stated in core-Lean form. -/
def Even (n : Nat) : Prop := n % 2 = 0

instance (n : Nat) : Decidable (Even n) :=
  inferInstanceAs (Decidable (n % 2 = 0))

/-- Finite sum `sum_{i=0}^{n} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => sumRange f n + f (n + 1)

/-- Convolution `sum_{i=0}^{n} f i * f (n-i)`. -/
def conv (f : Nat → Nat) (n : Nat) : Nat :=
  sumRange (fun i => f i * f (n - i)) n

theorem sumRange_eq (f g : Nat → Nat) (n : Nat) (h : ∀ i, i ≤ n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => simp [sumRange, h 0 (Nat.le_refl 0)]
  | succ n ih =>
    simp [sumRange, ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ n))), h (n + 1) (Nat.le_refl _)]

theorem conv_eq (f g : Nat → Nat) (n : Nat) (h : ∀ i, i ≤ n → f i = g i) :
    conv f n = conv g n := by
  unfold conv
  apply sumRange_eq
  intro i hi
  have h1 := h i hi
  have h2 := h (n - i) (Nat.sub_le _ _)
  simp [h1, h2]

theorem sumRange_peel (f : Nat → Nat) (N : Nat) :
    sumRange f (N + 2) = f 0 + sumRange (fun i => f (i + 1)) N + f (N + 2) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
      rw [sumRange, ih]
      simp [sumRange, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sumRange_sym_mod_two (f : Nat → Nat) (N : Nat)
    (h : ∀ k, k ≤ N → f (N - k) = f k) :
    sumRange f N % 2 = if N % 2 = 0 then f (N / 2) % 2 else 0 := by
  induction N using Nat.strongRecOn generalizing f with
  | ind N ih =>
    rcases N with _ | N
    · simp [sumRange]
    · rcases N with _ | N
      · have hf : f 1 = f 0 := by simpa using h 0 (by omega)
        simp [sumRange, hf]
        omega
      · let g : Nat → Nat := fun i => f (i + 1)
        have hg : ∀ k, k ≤ N → g (N - k) = g k := by
          intro k hk
          dsimp [g]
          have hh := h (k + 1) (by omega)
          have hcalc : (N - k) + 1 = (N + 2) - (k + 1) := by omega
          rw [hcalc]
          exact hh
        have hpeel := sumRange_peel f N
        have hprev := ih N (by omega) g hg
        rw [hpeel]
        have hsymN : f (N + 2) = f 0 := by simpa using h 0 (by omega)
        rw [hsymN]
        have hmod : (f 0 + sumRange g N + f 0) % 2 = sumRange g N % 2 := by omega
        rw [hmod, hprev]
        by_cases hN2even : (N + 2) % 2 = 0
        · have hNeven : N % 2 = 0 := by omega
          have hdiv : (N + 2) / 2 = N / 2 + 1 := by omega
          have hNp2mod : (N + 1 + 1) % 2 = 0 := by omega
          simp [hNp2mod, hNeven, hdiv, g]
        · have hNodd : N % 2 ≠ 0 := by omega
          simp [hN2even, hNodd]

/-- The support predicate: `n + 1` is a power of two. -/
def Mersenne (n : Nat) : Prop := ∃ k : Nat, n + 1 = 2 ^ k

noncomputable instance (n : Nat) : Decidable (Mersenne n) :=
  Classical.propDecidable _

/-- Characteristic function of Mersenne support. -/
noncomputable def mBool (n : Nat) : Nat := if Mersenne n then 1 else 0

theorem mBool_eq_one_iff (n : Nat) : mBool n = 1 ↔ Mersenne n := by
  simp [mBool]

theorem mBool_eq_zero_iff (n : Nat) : mBool n = 0 ↔ ¬ Mersenne n := by
  simp [mBool]

theorem conv_mBool_mod2 (m : Nat) :
    conv mBool m % 2 = if Mersenne (m + 1) then 1 else 0 := by
  have hsym : ∀ k, k ≤ m → mBool (m - k) * mBool (m - (m - k)) = mBool k * mBool (m - k) := by
    intro k hk
    have hk' : m - (m - k) = k := by omega
    rw [hk']
    exact Nat.mul_comm _ _
  have hpair := sumRange_sym_mod_two (fun i => mBool i * mBool (m - i)) m hsym
  unfold conv
  rw [hpair]
  by_cases hm2 : m % 2 = 0
  · have hmid : m - m / 2 = m / 2 := by omega
    have hsq : mBool (m / 2) * mBool (m / 2) = mBool (m / 2) := by
      unfold mBool
      split <;> simp
    simp only [hm2, ite_true, hmid, hsq]
    by_cases hM : Mersenne (m / 2)
    · have hMm : Mersenne (m + 1) := by
        obtain ⟨k, hk⟩ := hM
        refine ⟨k + 1, ?_⟩
        have h2 : m / 2 + 1 = 2 ^ k := hk
        have hm2eq : m = 2 * (m / 2) := by omega
        rw [hm2eq, Nat.pow_succ]
        omega
      simp [hM, hMm, mBool]
    · have hMm : ¬ Mersenne (m + 1) := by
        intro hm1
        obtain ⟨k, hk⟩ := hm1
        cases k with
        | zero => omega
        | succ k =>
          apply hM
          refine ⟨k, ?_⟩
          have hm2eq : m = 2 * (m / 2) := by omega
          rw [hm2eq, Nat.pow_succ] at hk
          omega
      simp [hM, hMm, mBool]
  · have hodd : ¬ Mersenne (m + 1) := by
      intro hm1
      obtain ⟨k, hk⟩ := hm1
      cases k with
      | zero => omega
      | succ k =>
        have he : m + 2 = 2 * 2 ^ k := by
          rw [Nat.pow_succ] at hk
          omega
        have : m % 2 = 0 := by omega
        omega
    simp [hm2, hodd]

/-- The odd-indexed parity sequence `b(m) = a(2*m+1) mod 2`. -/
noncomputable def b (n : Nat) : Bool :=
  Nat.strongRecOn n fun n ih =>
    match n with
    | 0 => true
    | m + 1 =>
      let f : Nat → Nat := fun i =>
        if hi : i ≤ m then
          (if ih i (Nat.lt_succ_of_le hi) then 1 else 0) *
          (if ih (m - i) (Nat.lt_succ_of_le (Nat.sub_le _ _)) then 1 else 0)
        else 0
      (sumRange f m % 2 == 1)

theorem b_zero : b 0 = true := by
  unfold b
  simp [Nat.strongRecOn, WellFounded.fix_eq]

private theorem b_succ_val (m : Nat) :
    b (m + 1) = ((conv (fun i => if b i then 1 else 0) m) % 2 == 1) := by
  unfold b
  rw [Nat.strongRecOn, WellFounded.fix_eq]
  simp only
  congr 1
  congr 1
  unfold conv
  apply sumRange_eq
  intro i hi
  simp only [show i ≤ m from hi, dite_true]
  rfl

theorem b_eq_mersenne (n : Nat) : b n = true ↔ Mersenne n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      constructor
      · intro _; exact ⟨0, by decide⟩
      · intro _; simp [b_zero]
    | succ m =>
      rw [b_succ_val]
      have hconv : conv (fun i => if b i then 1 else 0) m = conv mBool m := by
        apply conv_eq
        intro i hi
        by_cases hM : Mersenne i
        · have hbi : b i = true := (ih i (Nat.lt_succ_of_le hi)).mpr hM
          simp [hbi, mBool, hM]
        · have hbi : b i = false := by
            cases hb : b i with
            | false => rfl
            | true => exact absurd ((ih i (Nat.lt_succ_of_le hi)).mp hb) hM
          simp [hbi, mBool, hM]
      rw [hconv, conv_mBool_mod2]
      constructor
      · intro h
        by_cases hM : Mersenne (m + 1)
        · exact hM
        · simp [hM] at h
      · intro hM
        simp [hM]

/-- The A368635 coefficient parity, derived from the GF bisections. -/
noncomputable def a : Nat → Bool
  | 0 => true
  | n + 1 => if Even n then b (n / 2) else false

@[simp] theorem a_zero : a 0 = true := by simp [a]

theorem a_eq_true_iff (n : Nat) : a n = true ↔ Mersenne n := by
  cases n with
  | zero =>
    constructor
    · intro _; exact ⟨0, by decide⟩
    · intro _; simp [a]
  | succ m =>
    rw [a]
    by_cases hm : Even m
    · rw [ite_eq_left hm]
      rw [b_eq_mersenne]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        have hmr : m = 2 * (m / 2) := by
          have h := Nat.mod_add_div m 2
          unfold Even at hm
          omega
        rw [hmr, Nat.pow_succ]
        have h2 : m / 2 + 1 = 2 ^ k := hk
        omega
      · rintro ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          refine ⟨k, ?_⟩
          have hmr : m = 2 * (m / 2) := by
            have h := Nat.mod_add_div m 2
            unfold Even at hm
            omega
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
theorem a368635_conjecture (n : Nat) : a n = true ↔ ∃ k : Nat, n = 2 ^ k - 1 := by
  rw [a_eq_true_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨k, ?_⟩
    rw [hk, Nat.sub_add_cancel hp]

end OeisA368635

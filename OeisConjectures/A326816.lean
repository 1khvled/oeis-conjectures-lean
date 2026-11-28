import Init
import Init.Data.Nat.Bitwise.Lemmas

namespace OeisA326816

def IsPow2 (n : Nat) : Prop := ∃ k, n = 2 ^ k

def sumRange (f : Nat → Nat) : Nat → Nat
| 0 => f 0
| n+1 => sumRange f n + f (n+1)

theorem sumRange_peel (f : Nat → Nat) (N : Nat) :
    sumRange f (N+2) = f 0 + sumRange (fun i => f (i+1)) N + f (N+2) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
      rw [sumRange, ih]
      simp [sumRange, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem sumRange_sym_mod_two (f : Nat → Nat) (N : Nat)
    (h : ∀ k, k ≤ N → f (N-k) = f k) :
    sumRange f N % 2 = if N % 2 = 0 then f (N/2) % 2 else 0 := by
  induction N using Nat.strongRecOn generalizing f with
  | ind N ih =>
    rcases N with _ | N
    · simp [sumRange]
    · rcases N with _ | N
      · have hf : f 1 = f 0 := by simpa using h 0 (by omega)
        simp [sumRange, hf]
        omega
      · let g : Nat → Nat := fun i => f (i+1)
        have hg : ∀ k, k ≤ N → g (N-k) = g k := by
          intro k hk
          dsimp [g]
          have hh := h (k+1) (by omega)
          have hcalc : (N - k) + 1 = (N + 2) - (k + 1) := by omega
          rw [hcalc]
          exact hh
        have hpeel := sumRange_peel f N
        have hprev := ih N (by omega) g hg
        rw [hpeel]
        have hsymN : f (N+2) = f 0 := by simpa using h 0 (by omega)
        rw [hsymN]
        have hmod : (f 0 + sumRange g N + f 0) % 2 = sumRange g N % 2 := by omega
        rw [hmod, hprev]
        by_cases hN2even : (N+2) % 2 = 0
        · have hNeven : N % 2 = 0 := by omega
          have hdiv : (N+2)/2 = N/2 + 1 := by omega
          have hNp2mod : (N+1+1) % 2 = 0 := by omega
          simp [hNp2mod, hNeven, hdiv, g]
        · have hNodd : N % 2 ≠ 0 := by omega
          simp [hN2even, hNodd]

def aux (n : Nat) (hpos : 1 < n) (ih : ∀ m, m < n → Nat) : Nat → Nat
| 0 => 0
| k+1 => if hk : k+1 ≤ n then
    aux n hpos ih k +
    ih ((n - (k+1)) &&& (k+1)) (by
      have hsub : n - (k+1) < n := by omega
      have hle : ((n - (k+1)) &&& (k+1)) ≤ n - (k+1) := Nat.and_le_left
      exact Nat.lt_of_le_of_lt hle hsub)
  else 0
termination_by x => x

def a (n : Nat) : Nat :=
  if h0 : n = 0 then 0
  else if h1 : n = 1 then 1
  else aux n (by omega) (fun m hm => a m) n
termination_by n
decreasing_by exact hm

theorem a_zero : a 0 = 0 := by unfold a; simp
theorem a_one : a 1 = 1 := by unfold a; simp

theorem not_pow2_zero : ¬ IsPow2 0 := by
  rintro ⟨k, hk⟩
  have hp := Nat.two_pow_pos k
  omega

theorem one_pow2 : IsPow2 1 := ⟨0, by simp⟩

theorem a_rec (n : Nat) (h : 1 < n) :
    a n = aux n (by omega) (fun m _hm => a m) n := by
  rw [a.eq_1 n]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

theorem aux_eq_sum_a (n : Nat) (hpos : 1 < n) : ∀ k, k ≤ n →
    aux n hpos (fun m _hm => a m) k =
      sumRange (fun j => if j = 0 then 0 else a ((n - j) &&& j)) k := by
  intro k hk
  induction k with
  | zero => simp [aux, sumRange]
  | succ k ih =>
      have hk' : k ≤ n := by omega
      have hs : k+1 ≤ n := hk
      simp [aux, sumRange, ih hk', hs]

theorem pow2_double_iff {m : Nat} (hm : 0 < m) :
    IsPow2 (2*m) ↔ IsPow2 m := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        simp at hk
        omega
    | succ k =>
        refine ⟨k, ?_⟩
        rw [Nat.pow_succ'] at hk
        omega
  · rintro ⟨k, rfl⟩
    refine ⟨k+1, ?_⟩
    rw [Nat.pow_succ']

noncomputable section
open Classical

theorem a326816_conjecture (n : Nat) :
    a n % 2 = if IsPow2 n then 1 else 0 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst n
      simp [a, not_pow2_zero]
    by_cases h1 : n = 1
    · subst n
      simp [a, one_pow2]
    have hpos : 1 < n := by omega
    let f : Nat → Nat := fun j => if j = 0 then 0 else a ((n - j) &&& j)
    have hrec : a n = sumRange f n := by
      rw [a_rec n hpos]
      exact aux_eq_sum_a n hpos n (Nat.le_refl n)
    have hsym : ∀ k, k ≤ n → f (n - k) = f k := by
      intro k hk
      dsimp [f]
      by_cases hk0 : k = 0
      · subst k
        simp [a_zero]
      by_cases hkn : k = n
      · subst k
        simp [a_zero]
      by_cases hnk0 : n - k = 0
      · have : k = n := by omega
        contradiction
      simp [hk0, hnk0]
      have hsub : n - (n - k) = k := by omega
      rw [hsub, Nat.and_comm]
    have hpair := sumRange_sym_mod_two f n hsym
    rw [hrec, hpair]
    by_cases hne : n % 2 = 0
    · have hmpos : 0 < n / 2 := by omega
      have hsubm : n - n/2 = n/2 := by omega
      have hmne : n / 2 ≠ 0 := by omega
      have hfmid : f (n/2) = a (n/2) := by
        dsimp [f]
        simp [hmne, hsubm, Nat.and_self]
      rw [hfmid, ih (n/2) (by omega)]
      have hp : IsPow2 (n/2) ↔ IsPow2 n := by
        have hn2 : n = 2 * (n/2) := by omega
        have hn2eq : IsPow2 n ↔ IsPow2 (2 * (n/2)) := by
          rw [hn2]
          simp
        exact (pow2_double_iff hmpos).symm.trans hn2eq.symm
      by_cases hp2 : IsPow2 (n/2)
      · have : IsPow2 n := hp.mp hp2
        simp [hne, hp2, this]
      · have : ¬ IsPow2 n := by intro hn; exact hp2 (hp.mpr hn)
        simp [hne, hp2, this]
    · have hnnot : ¬ IsPow2 n := by
        rintro ⟨k, rfl⟩
        cases k with
        | zero => omega
        | succ k => simp [Nat.pow_succ'] at hne
      simp [hne, hnnot]

end

end OeisA326816

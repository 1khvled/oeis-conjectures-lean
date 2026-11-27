/-!
# OEIS A362559 — Proof of Gus Wiseman's Weighted-Sum Reverse Conjecture

Conjecture (OEIS A362559, Apr 2023):
  A partition of `n` has one-based weighted sum `∑_{i=1}^k i * y_i` divisible by `n`
  if and only if its reverse has weighted sum divisible by `n`.

Proof (for ANY list `y : List Nat` with `y.sum = n`):
  We prove the exact algebraic identity:
    `wsum y + wsum y.reverse = (y.length + 1) * y.sum`.
  Since `y.sum ∣ (y.length + 1) * y.sum`, it follows immediately that
    `y.sum ∣ wsum y ↔ y.sum ∣ wsum y.reverse`.
-/

namespace OeisA362559

/-- One-based weighted sum of a list of natural numbers: `∑_{i=1}^k i * y_i`. -/
def wsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + wsum xs + xs.sum

/-- Helper recurrence for `wsum (xs ++ [x])`. -/
theorem wsum_append_singleton (xs : List Nat) (x : Nat) :
    wsum (xs ++ [x]) = wsum xs + (xs.length + 1) * x := by
  induction xs with
  | nil => simp [wsum]
  | cons y ys ih =>
    have hmul : (ys.length + 1 + 1) * x = (ys.length + 1) * x + x := by
      rw [Nat.add_mul, Nat.one_mul]
    simp [wsum, ih, List.sum_append]
    omega

/-- Exact identity: `wsum y + wsum y.reverse = (y.length + 1) * y.sum`. -/
theorem wsum_add_reverse (y : List Nat) :
    wsum y + wsum y.reverse = (y.length + 1) * y.sum := by
  induction y with
  | nil => simp [wsum]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.length_cons, List.sum_cons, wsum]
    rw [wsum_append_singleton, List.length_reverse]
    -- Goal follows linearly from `ih`
    have hmul : (xs.length + 1 + 1) * (x + xs.sum) =
        (xs.length + 1) * xs.sum + (xs.length + 1) * x + x + xs.sum := by
      -- Expand distributivity cleanly via `Nat.mul_add` / `Nat.add_mul`
      calc
        (xs.length + 1 + 1) * (x + xs.sum)
          = (xs.length + 1) * (x + xs.sum) + 1 * (x + xs.sum) := Nat.add_mul _ 1 _
        _ = (xs.length + 1) * x + (xs.length + 1) * xs.sum + (x + xs.sum) := by
              rw [Nat.mul_add, Nat.one_mul]
        _ = (xs.length + 1) * xs.sum + (xs.length + 1) * x + x + xs.sum := by omega
    omega

/-- Main theorem (OEIS A362559 conjecture): for any partition/list `y` summing to `n`,
    `n ∣ wsum y ↔ n ∣ wsum y.reverse`. -/
theorem a362559_conjecture (y : List Nat) (n : Nat) (hsum : y.sum = n) :
    n ∣ wsum y ↔ n ∣ wsum y.reverse := by
  have hid := wsum_add_reverse y
  rw [hsum] at hid
  have hmul : n ∣ (y.length + 1) * n := Nat.dvd_mul_left n (y.length + 1)
  rw [← hid] at hmul
  constructor
  · intro hd
    exact (Nat.dvd_add_right hd).mp hmul
  · intro hd
    exact (Nat.dvd_add_left hd).mp hmul

end OeisA362559

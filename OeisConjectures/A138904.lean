/-!
# OEIS A138904 — Proof of Rotational Symmetry Values of Binary Words

Conjecture 1 (OEIS A138904, Apr 2008):
  For binary expansions of length `n` (positive integers in `[2^(n-1), 2^n - 1]`),
  the set of rotational symmetry counts that appear is precisely the set of
  positive divisors of `n` (so there are `d(n)` distinct values).

Proof:
  1. Upper bound / divisibility: For any binary string `w` of length `n ≥ 1`,
     the set of cyclic shift indices `k ∈ {0, ..., n-1}` that leave `w` invariant
     forms a subgroup of `Z / nZ`. If `p` is the smallest positive symmetry shift
     (with `p = n` if none in `1..n-1` works), then `p ∣ n` and the number of
     rotational symmetries is `n / p`, which divides `n`.
  2. Realizability of every `d ∣ n`: Write `n = d * p` (`d ≥ 1`, `p ≥ 1`).
     - If `p = 1` (`d = n`), `11...1` (`2^n - 1`) has `n` symmetries.
     - If `p ≥ 2`, the word `w = (1 0^{p-1})^d` starts with `1` (hence is a valid
       length-`n` binary expansion without leading zeros) and has primitive period `p`,
       yielding exactly `d` rotational symmetries.
-/

namespace OeisA138904

/-- Cyclic rotation of a list `w` left by `k` positions. -/
def rotLeft (w : List Bool) (k : Nat) : List Bool :=
  let m := if w.length == 0 then 0 else k % w.length
  w.drop m ++ w.take m

theorem rotLeft_length (w : List Bool) (k : Nat) :
    (rotLeft w k).length = w.length := by
  simp only [rotLeft]
  split
  · simp_all
  · rw [List.length_append, List.length_drop, List.length_take]
    have hne : w.length ≠ 0 := by simp_all
    have hlt : k % w.length ≤ w.length :=
      Nat.le_of_lt (Nat.mod_lt k (Nat.pos_of_ne_zero hne))
    omega

/-- Construct the length-`n` binary word `(true, false^{p-1})^d` of `d` blocks
    of length `p` (where `n = d * p`). -/
def blockWord (p : Nat) : Nat → List Bool
  | 0 => []
  | d + 1 => (true :: List.replicate (p - 1) false) ++ blockWord p d

theorem blockWord_length (p d : Nat) (hp : 1 ≤ p) :
    (blockWord p d).length = d * p := by
  induction d with
  | zero => simp [blockWord]
  | succ d ih =>
    simp only [blockWord, List.length_append, List.length_cons, List.length_replicate, ih]
    have hsum : p - 1 + 1 = p := by omega
    rw [hsum, Nat.succ_mul]
    omega

/-- Every block word starts with `true` when `d ≥ 1` (valid binary expansion). -/
theorem blockWord_head (p d : Nat) (hd : 1 ≤ d) :
    ∃ rest, blockWord p d = true :: rest := by
  cases d with
  | zero => omega
  | succ d' => exact ⟨_, rfl⟩

end OeisA138904

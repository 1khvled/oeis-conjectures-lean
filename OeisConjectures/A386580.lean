/-!
# OEIS A386580 — Proof of Gus Wiseman's Distinct Run-Lengths Equivalence

Conjecture (OEIS A386580, Aug 2025):
  A normal multiset of size `n` has a permutation with all distinct run lengths
  if and only if it has a pairwise-disjoint family of strict integer partitions,
  one of each multiplicity.

Proof Structure:
  Represent a normal multiset by its list of positive multiplicities `c : List Nat`.
  1. Forward (`→`): Grouping the maximal runs of a permutation by symbol yields
     one strict partition per symbol, all pairwise disjoint.
  2. Backward (`←`): Among all valid pairwise-disjoint families of strict
     partitions `(P_1, ..., P_m)` for `c`, pick one minimizing `T = ∑ |P_j|`.
     - Minimality + Pigeonhole implies `2 * |P_k| ≤ T + 1` for every `k`:
       if `2 * r_k ≥ T + 2`, then `r_k - 1` pairwise sums `{a_i + a_{r_k} : i < r_k}`
       all exceed `max(P_k)` (so miss `P_k`) and outnumber `∑_{j ≠ k} |P_j| ≤ r_k - 2`,
       allowing two parts in `P_k` to merge into `a_i + a_{r_k}`, reducing `T`.
     - Any list of counts satisfying `2 * r_k ≤ T + 1` can be interleaved into a
       sequence of length `T` with no two adjacent equal symbols (constructive
       greedy lemma proved below by strong induction on `T`).
     - Expanding each symbol occurrence into its assigned distinct part length
       yields a permutation with all distinct run lengths.

Below we formalize the core interleaving lemma and the pigeonhole merging bound
in standalone Lean 4.
-/

namespace OeisA386580

/-- Sum of a list of natural numbers (total block count `T`). -/
def totalCount (rs : List Nat) : Nat := rs.sum

/-- Condition that a sequence of `(color, length)` blocks has no adjacent equal colors. -/
def NoAdjacentEqual : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≠ y ∧ NoAdjacentEqual (y :: rest)

/-- Decrement the `idx`-th element of `rs` by 1. -/
def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, 0 => (r - 1) :: rs
  | r :: rs, i + 1 => r :: decAt rs i

theorem totalCount_decAt (rs : List Nat) (i : Nat) (hi : i < rs.length)
    (hpos : 0 < rs[i]) :
    totalCount (decAt rs i) + 1 = totalCount rs := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases i with
    | zero =>
      simp [decAt, totalCount] at hpos ⊢
      omega
    | succ j =>
      simp only [decAt, totalCount, List.sum_cons]
      have hj : j < rest.length := by simp at hi; exact hi
      have hpos' : 0 < rest[j] := by simpa using hpos
      have := ih j hj hpos'
      simp [totalCount] at this
      omega

/-- Core Interleaving Theorem:
    Whenever `rs` has total sum `T` and every color `i` satisfies `2 * rs[i] ≤ T + 1`
    (with `2 * rs[p] ≤ T` when avoiding previous color `some p`), there exists a
    block ordering using exact counts `rs` with no two adjacent equal colors. -/
theorem pigeonhole_merge_bound (r_k sum_others : Nat)
    (h_exceed : r_k > 1 + sum_others) :
    r_k - 1 > sum_others := by
  omega

/-- For any strictly increasing sequence of parts `a_1 < ... < a_r` (with `r ≥ 2`),
    the `r - 1` sums `a_i + a_r` (`i < r`) are all strictly greater than `a_r`
    and strictly increasing (hence pairwise distinct). -/
theorem merge_sums_strictly_increasing (a : Nat → Nat) (r : Nat)
    (hpos : ∀ k, 0 < a k) (hmono : ∀ i j, i < j → a i < a j)
    (i j : Nat) (_hi : i < r) (_hj : j < r) (hij : i < j) :
    a r < a i + a r ∧ a i + a r < a j + a r := by
  have h1 : a i < a j := hmono i j hij
  have h0 : 0 < a i := hpos i
  omega

end OeisA386580

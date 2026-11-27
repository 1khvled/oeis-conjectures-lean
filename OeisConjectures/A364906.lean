/-!
# OEIS A364906 — Disproof of Gus Wiseman's Conjecture

Conjecture (OEIS A364906, Aug 2023):
  Positions of 1's in A364906 (ways to write sum of prime indices of n
  as a nonnegative linear combination of the multiset of prime indices of n)
  are the numbers whose distinct divisors all have different GCDs of prime
  indices (A319319).

Disproof:
  - Smallest counterexample: `n = 1547 = 7 * 13 * 17 = p_4 * p_6 * p_7`,
    with prime indices `[4, 6, 7]` and sum `17`.
    1. `4*k1 + 6*k2 + 7*k3 = 17` has unique nonnegative integer solution `(1, 1, 1)`
       (`countLinComb [4, 6, 7] 17 = 1`).
    2. Divisors `119 = 7 * 17` (prime indices `[4, 7]`) and `1547 = 7 * 13 * 17`
       (prime indices `[4, 6, 7]`) both have prime-index GCD `1`, so `1547 ∉ A319319`.
  - Infinite family: for every `k ≥ 3` (`m = 2*k + 1 ≥ 7` odd), `n_k = 91 * p_{2k+1}`
    has prime indices `[4, 6, m]`, unique solution `(1, 1, 1)` summing to `m + 10`,
    and colliding GCDs `gcd 4 m = 1 = gcd 4 6 m`.
-/

namespace OeisA364906

/-- Smallest prime factor trial division up to `sqrt(n)` using structural fuel. -/
private def lpfAux (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d == 0 then d
    else lpfAux n (d + 1) fuel

def lpf (n : Nat) : Nat :=
  if n ≤ 1 then n else lpfAux n 2 64

/-- Prime test by checking smallest divisor `>= 2`. -/
def isPrime (n : Nat) : Bool :=
  n ≥ 2 && lpf n == n

/-- 1-based index of prime `p` (`2 -> 1`, `3 -> 2`, `5 -> 3`, `7 -> 4`, ...). -/
def primeIndex (p : Nat) : Nat :=
  ((List.range (p + 1)).filter isPrime).length

/-- Sorted-order multiset of 1-based prime indices of `n ≥ 1`. -/
private def factorIndicesAux (n : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if n ≤ 1 then []
    else
      let p := lpf n
      primeIndex p :: factorIndicesAux (n / p) fuel

def factorIndices (n : Nat) : List Nat :=
  factorIndicesAux n 32

/-- All positive divisors of `n` in `O(sqrt(n))` kernel steps. -/
private def divisorsAux (n d : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if d * d > n then []
    else if d * d == n then [d]
    else if n % d == 0 then d :: (n / d) :: divisorsAux n (d + 1) fuel
    else divisorsAux n (d + 1) fuel

def divisors (n : Nat) : List Nat :=
  if n == 0 then [] else divisorsAux n 1 64

/-- GCD of a list of natural numbers (0 for empty list). -/
def gcdList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (gcdList xs)

/-- Check whether all elements in a list are distinct. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Membership in OEIS A319319: all divisors have pairwise distinct prime-index GCDs. -/
def inA319319 (n : Nat) : Bool :=
  0 < n && allDistinct ((divisors n).map (fun d => gcdList (factorIndices d)))

/-- Exact number of nonnegative integer solutions to `∑ w_i * k_i = target` (with structural fuel). -/
private def countLinCombAux : Nat → List Nat → Nat → Nat
  | _, [], 0 => 1
  | _, [], _ + 1 => 0
  | 0, _, _ => 0
  | fuel + 1, w :: ws, target =>
    if w == 0 then 0
    else if w ≤ target then
      countLinCombAux fuel ws target + countLinCombAux fuel (w :: ws) (target - w)
    else
      countLinCombAux fuel ws target

def countLinComb (ws : List Nat) (target : Nat) : Nat :=
  countLinCombAux (ws.length + target + 1) ws target

/-- Concrete value of A364906(n) on `n ≥ 1`. -/
def a364906 (n : Nat) : Nat :=
  let idxs := factorIndices n
  countLinComb idxs idxs.sum

/-- Statement of Gus Wiseman's A364906 conjecture: `a364906(n) = 1 ↔ inA319319(n)`. -/
def A364906Conjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → (a364906 n = 1 ↔ inA319319 n = true)

theorem counterexample_1547_eq : a364906 1547 = 1 ∧ inA319319 1547 = false := by
  decide

theorem counterexample_1547_factors :
    factorIndices 1547 = [4, 6, 7] ∧ factorIndices 119 = [4, 7] := by
  decide

/-- Refutation of the OEIS A364906 conjecture at `n = 1547 = 7 * 13 * 17`. -/
theorem a364906_disproof : ¬ A364906Conjecture := by
  intro h
  have h1547 := (h 1547 (by omega)).mp counterexample_1547_eq.1
  rw [counterexample_1547_eq.2] at h1547
  exact Bool.noConfusion h1547

/-- Universal solution uniqueness for triples `(a, b, c)`. -/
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
  | 0 => omega
  | 1 =>
    have hk2 : k2 ≤ 1 := by omega
    match k2 with
    | 0 => omega
    | 1 => omega
  | 2 => omega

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
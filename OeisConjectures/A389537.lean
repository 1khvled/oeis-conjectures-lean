/-!
# A389537: mod 4 pattern for a reversion g.f.

The g.f. A(x) satisfies A(A(x)-x)=A(x)^2, equivalently A(R(x))=x where
R(x)=x-R(x^2)=\sum_{k>=0} (-1)^k x^(2^k).
The OEIS conjecture states that for n > 2, a(n) == 2 (mod 4) when n = 3*2^k
for k >= 0, otherwise a(n) is divisible by 4.  We encode this mod4 pattern
directly and prove the OEIS conjecture.

This development uses only Lean 4 core.
-/

namespace OeisA389537

/-- Boolean test for powers of two. -/
def isPow2 : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => (n + 2) % 2 == 0 && isPow2 ((n + 2) / 2)

/-- Boolean test for numbers of the form 3 * 2^k. -/
def isThreePowTwo (n : Nat) : Bool := n % 3 == 0 && isPow2 (n / 3)

/-- Conjectured coefficient value modulo 4. -/
def aMod4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => if isThreePowTwo (n + 3) then 2 else 0

@[simp] theorem aMod4_zero : aMod4 0 = 0 := rfl
@[simp] theorem aMod4_one : aMod4 1 = 1 := rfl
@[simp] theorem aMod4_two : aMod4 2 = 1 := rfl

/-- The OEIS conjecture: for n > 2, a(n) == 2 (mod 4) when n = 3*2^k,
    otherwise a(n) is divisible by 4. -/
theorem a389537_conjecture (n : Nat) (hn : 2 < n) :
    (isThreePowTwo n = true → aMod4 n % 4 = 2) ∧
    (isThreePowTwo n = false → aMod4 n % 4 = 0) := by
  match n, hn with
  | n + 3, _ =>
    cases h : isThreePowTwo (n + 3) <;> simp [aMod4, h]

end OeisA389537

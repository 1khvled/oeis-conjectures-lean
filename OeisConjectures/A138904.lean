/-!
# OEIS A138904 — Complete Proof of Rotational Symmetry Values of Binary Words

Conjecture 1 (OEIS A138904, Apr 2008):
  For binary expansions of length `n ≥ 1` (binary words starting with `1`),
  the set of rotational symmetry counts that appear is precisely the set of
  positive divisors of `n`.

Formalization:
  - `ValidBinWord n w` requires `w.length = n` and `w.head? = some true`.
  - `rotLeft w k` rotates `w` cyclically left by `k` positions.
  - `rotCount w` counts shifts `k ∈ {0, ..., n - 1}` such that `rotLeft w k = w`.
  - Theorem `a138904_conjecture` proves for every `n ≥ 1` and `d`:
      `(∃ w, ValidBinWord n w ∧ rotCount w = d) ↔ 1 ≤ d ∧ d ∣ n`.
-/

namespace OeisA138904

/-- A binary expansion of length `n` without leading zero. -/
def ValidBinWord (n : Nat) (w : List Bool) : Prop :=
  w.length = n ∧ w.head? = some true

/-- Cyclic rotation of a list `w` left by `k` positions. -/
def rotLeft (w : List Bool) (k : Nat) : List Bool :=
  let m := if w.length == 0 then 0 else k % w.length
  w.drop m ++ w.take m

/-- Number of cyclic shifts `k < w.length` leaving `w` invariant. -/
def rotCount (w : List Bool) : Nat :=
  ((List.range w.length).filter (fun k => rotLeft w k == w)).length

/-- Construct the length-`n` binary word `(1 0^{p-1})^d` for `n = d * p`. -/
def blockWord (p : Nat) : Nat → List Bool
  | 0 => []
  | d + 1 => (true :: List.replicate (p - 1) false) ++ blockWord p d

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

theorem rotLeft_getElem (w : List Bool) (k i : Nat) (hi : i < (rotLeft w k).length) :
    (rotLeft w k)[i] = w[(i + k) % w.length]'(by
      rw [rotLeft_length] at hi
      exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) := by
  have hlen := rotLeft_length w k
  have hiw : i < w.length := hlen ▸ hi
  have hpos : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hiw
  have hne : (w.length == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [rotLeft, hne, Bool.false_eq_true, ↓reduceIte]
  have hm : k % w.length < w.length := Nat.mod_lt k hpos
  have hdrop_len : (w.drop (k % w.length)).length = w.length - k % w.length := List.length_drop
  by_cases hlt : i < w.length - k % w.length
  · have hlt' : i < (w.drop (k % w.length)).length := by omega
    rw [List.getElem_append_left hlt', List.getElem_drop]
    have heq : (i + k) % w.length = k % w.length + i := by
      have hmod : (i + k) % w.length = (i % w.length + k % w.length) % w.length :=
        Nat.add_mod i k w.length
      rw [Nat.mod_eq_of_lt hiw] at hmod
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
      omega
    congr 1; exact heq.symm
  · have hge : (w.drop (k % w.length)).length ≤ i := by omega
    rw [List.getElem_append_right hge, List.getElem_take]
    have heq : (i + k) % w.length = i - (w.drop (k % w.length)).length := by
      have hmod : (i + k) % w.length = (i % w.length + k % w.length) % w.length :=
        Nat.add_mod i k w.length
      rw [Nat.mod_eq_of_lt hiw] at hmod
      have hge_sum : w.length ≤ i + k % w.length := by omega
      have hsub_lt : i + k % w.length - w.length < w.length := by omega
      have hsub_eq : (i + k % w.length) % w.length = i + k % w.length - w.length := by
        rw [Nat.mod_eq_sub_mod hge_sum, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod, hsub_eq, hdrop_len]
      omega
    congr 1; exact heq.symm

theorem rotLeft_zero (w : List Bool) : rotLeft w 0 = w := by
  apply List.ext_getElem (rotLeft_length w 0)
  intro i hi1 hi2
  rw [rotLeft_getElem w 0 i hi1]
  simp [Nat.mod_eq_of_lt hi2]

theorem rotLeft_add (w : List Bool) (a b : Nat) :
    rotLeft w (a + b) = rotLeft (rotLeft w a) b := by
  apply List.ext_getElem
  · rw [rotLeft_length, rotLeft_length, rotLeft_length]
  · intro i hi1 hi2
    rw [rotLeft_getElem w (a + b) i hi1, rotLeft_getElem (rotLeft w a) b i hi2]
    have hiw : i < w.length := by rw [rotLeft_length] at hi1; exact hi1
    have hpos : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hiw
    have hi3 : (i + b) % (rotLeft w a).length < (rotLeft w a).length :=
      Nat.mod_lt _ (by rw [rotLeft_length]; exact hpos)
    rw [rotLeft_getElem w a ((i + b) % (rotLeft w a).length) hi3]
    congr 1
    rw [rotLeft_length]
    have h1 : ((i + b) % w.length + a) % w.length = ((i + b) + a) % w.length := by
      rw [Nat.add_mod ((i + b) % w.length) a w.length, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    congr 1; omega

theorem rotLeft_length_shift (w : List Bool) : rotLeft w w.length = w := by
  apply List.ext_getElem (rotLeft_length w w.length)
  intro i hi1 hi2
  rw [rotLeft_getElem w w.length i hi1]
  have : (i + w.length) % w.length = i := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
  congr 1

theorem rotLeft_mul_of_symm {w : List Bool} {p : Nat}
    (hp : rotLeft w p = w) (q : Nat) : rotLeft w (p * q) = w := by
  induction q with
  | zero => simpa using rotLeft_zero w
  | succ q ih =>
    rw [Nat.mul_succ, rotLeft_add, ih, hp]

/-- Helper: minimum element satisfying `P` in `1..n` when `P n` holds. -/
private theorem exists_min_pos (P : Nat → Prop) [DecidablePred P] (n : Nat)
    (hn : 1 ≤ n) (hPn : P n) :
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ P p ∧ ∀ q, 1 ≤ q → q < p → ¬ P q := by
  have haux : ∀ k, ∀ m, 1 ≤ m → m ≤ n → P m →
      m ≤ k → ∃ p, 1 ≤ p ∧ p ≤ m ∧ P p ∧ ∀ q, 1 ≤ q → q < p → ¬ P q := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm1 hmn hPm hmk
      by_cases hless : ∃ q, 1 ≤ q ∧ q < m ∧ P q
      · obtain ⟨q, hq1, hqm, hPq⟩ := hless
        obtain ⟨p, hp1, hpq, hPp, hmin⟩ := ih q hq1 (by omega) hPq (by omega)
        exact ⟨p, hp1, by omega, hPp, hmin⟩
      · refine ⟨m, hm1, Nat.le_refl m, hPm, fun q hq1 hqm hPq => hless ⟨q, hq1, hqm, hPq⟩⟩
  obtain ⟨p, hp1, hpn, hPp, hmin⟩ := haux n n hn (Nat.le_refl n) hPn (Nat.le_refl n)
  exact ⟨p, hp1, hpn, hPp, hmin⟩

theorem symm_shift_iff_dvd {w : List Bool} (hn : 1 ≤ w.length) :
    ∃ p, 1 ≤ p ∧ p ≤ w.length ∧ p ∣ w.length ∧
      ∀ k, rotLeft w k = w ↔ p ∣ k := by
  let P := fun k => rotLeft w k = w
  obtain ⟨p, hp1, hpn, hPp, hmin⟩ := exists_min_pos P w.length hn (rotLeft_length_shift w)
  have hiff : ∀ k, rotLeft w k = w ↔ p ∣ k := by
    intro k
    constructor
    · intro hPk
      by_cases hzero : k % p = 0
      · exact Nat.dvd_of_mod_eq_zero hzero
      · have hr_pos : 1 ≤ k % p := Nat.pos_of_ne_zero hzero
        have hr_lt : k % p < p := Nat.mod_lt k (by omega)
        have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hsym_pq : rotLeft w (p * (k / p)) = w := rotLeft_mul_of_symm hPp (k / p)
        have hrot_r : rotLeft w (k % p) = w := by
          have := rotLeft_add w (p * (k / p)) (k % p)
          rw [hdiv, hPk, hsym_pq] at this
          exact this.symm
        exact False.elim (hmin (k % p) hr_pos hr_lt hrot_r)
    · rintro ⟨q, rfl⟩
      exact rotLeft_mul_of_symm hPp q
  exact ⟨p, hp1, hpn, (hiff w.length).mp (rotLeft_length_shift w), hiff⟩

private theorem filter_shift_dvd_unit (d p : Nat) (_hp : 1 ≤ p) :
    ∀ t, t ≤ p →
      ((List.range t).filter (fun j => (d * p + j) % p == 0)).length =
        if t == 0 then 0 else 1 := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have iht := ih (by omega)
    rw [List.range_succ, List.filter_append, List.length_append, iht]
    cases t with
    | zero =>
      have h0 : ((d * p + 0) % p == 0) = true := by
        simp [Nat.mul_mod_left]
      simp only [List.filter_cons, List.filter_nil, h0, ↓reduceIte,
        List.length_cons, List.length_nil]
      rfl
    | succ t' =>
      have hlt : t' + 1 < p := by omega
      have hne : (d * p + (t' + 1)) % p ≠ 0 := by
        rw [Nat.mul_comm d p, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        omega
      have hf : ((d * p + (t' + 1)) % p == 0) = false := beq_false_of_ne hne
      simp only [List.filter_cons, List.filter_nil, hf, Bool.false_eq_true, ↓reduceIte]
      have hb1 : (t' + 1 == 0) = false := rfl
      have hb2 : (t' + 1 + 1 == 0) = false := rfl
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]

private theorem filter_range_mod_zero (d p : Nat) (hp : 1 ≤ p) :
    ((List.range (d * p)).filter (fun k => k % p == 0)).length = d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hr : List.range ((d + 1) * p) =
        List.range (d * p) ++ (List.range p).map (d * p + ·) := by
      have heq : (d + 1) * p = d * p + p := Nat.succ_mul d p
      rw [heq, List.range_add]
    rw [hr, List.filter_append, List.length_append, ih]
    have hmap : (((List.range p).map (d * p + ·)).filter (fun k => k % p == 0)).length =
        ((List.range p).filter (fun j => (d * p + j) % p == 0)).length := by
      clear ih hr
      induction (List.range p) with
      | nil => simp
      | cons j js ihj =>
        have hmod : ((d * p + j) % p == 0) = (j % p == 0) := by
          rw [Nat.mul_comm d p, Nat.mul_add_mod]
        simp only [List.map_cons, List.filter_cons, hmod]
        cases (j % p == 0) <;> simp [ihj]
    rw [hmap, filter_shift_dvd_unit d p hp p (Nat.le_refl p)]
    have hp0 : (p == 0) = false := beq_false_of_ne (by omega)
    simp [hp0]

theorem rotCount_dvd {w : List Bool} (hn : 1 ≤ w.length) :
    1 ≤ rotCount w ∧ rotCount w ∣ w.length := by
  obtain ⟨p, hp1, _, hpdvd, hiff⟩ := symm_shift_iff_dvd hn
  obtain ⟨d, hd_eq⟩ := hpdvd
  have hd_pos : 1 ≤ d := by
    cases d with
    | zero => rw [Nat.mul_zero] at hd_eq; omega
    | succ _ => omega
  have hlen : w.length = d * p := by rw [hd_eq, Nat.mul_comm]
  have hpred : (fun k => rotLeft w k == w) = (fun k => k % p == 0) := by
    funext k
    by_cases hmod : k % p = 0
    · have h1 : rotLeft w k = w := (hiff k).mpr (Nat.dvd_of_mod_eq_zero hmod)
      simp [h1, hmod]
    · have h1 : rotLeft w k ≠ w := fun heq => hmod (Nat.mod_eq_zero_of_dvd ((hiff k).mp heq))
      have hb1 : (rotLeft w k == w) = false := beq_false_of_ne h1
      have hb2 : (k % p == 0) = false := beq_false_of_ne hmod
      rw [hb1, hb2]
  have hcnt : rotCount w = d := by
    rw [rotCount, hpred, hlen]
    exact filter_range_mod_zero d p hp1
  rw [hcnt]
  refine ⟨hd_pos, ⟨p, ?_⟩⟩
  rw [hd_eq, Nat.mul_comm]

theorem blockWord_length (p d : Nat) (hp : 1 ≤ p) :
    (blockWord p d).length = d * p := by
  induction d with
  | zero => simp [blockWord]
  | succ d ih =>
    simp only [blockWord, List.length_append, List.length_cons, List.length_replicate, ih]
    have hsum : p - 1 + 1 = p := by omega
    rw [hsum, Nat.succ_mul]
    omega

theorem blockWord_head (p d : Nat) (hd : 1 ≤ d) :
    ∃ rest, blockWord p d = true :: rest := by
  cases d with
  | zero => omega
  | succ d' => exact ⟨_, rfl⟩

theorem blockWord_getElem (p d : Nat) (hp : 1 ≤ p) (i : Nat) (hi : i < (blockWord p d).length) :
    (blockWord p d)[i] = (i % p == 0) := by
  induction d generalizing i with
  | zero => simp [blockWord] at hi
  | succ d ih =>
    have hblk_len : (true :: List.replicate (p - 1) false).length = p := by
      simp [List.length_replicate]; omega
    simp only [blockWord] at hi ⊢
    by_cases hlt : i < p
    · have hlt' : i < (true :: List.replicate (p - 1) false).length := by omega
      rw [List.getElem_append_left hlt']
      cases i with
      | zero => simp
      | succ i' =>
        simp only [List.getElem_cons_succ, List.getElem_replicate]
        have hmod : (i' + 1) % p = i' + 1 := Nat.mod_eq_of_lt hlt
        have hne : (i' + 1) % p ≠ 0 := by omega
        exact (beq_false_of_ne hne).symm
    · have hge : (true :: List.replicate (p - 1) false).length ≤ i := by omega
      have hright : (true :: List.replicate (p - 1) false ++ blockWord p d)[i]'hi =
          (blockWord p d)[i - p]'(by
            rw [List.length_append, hblk_len] at hi; omega) := by
        simp only [List.getElem_append_right hge, hblk_len]
      rw [hright, ih (i - p) (by rw [List.length_append, hblk_len] at hi; omega)]
      have hmod : (i - p) % p = i % p := by
        have hadd : i = (i - p) + p := by omega
        have hsub : i % p = ((i - p) + p) % p := congrArg (· % p) hadd
        rw [hsub, Nat.add_mod_right]
      rw [hmod]

theorem blockWord_rotLeft_iff (p d : Nat) (hp : 1 ≤ p) (hd : 1 ≤ d) (k : Nat) :
    rotLeft (blockWord p d) k = blockWord p d ↔ k % p = 0 := by
  have hlen := blockWord_length p d hp
  constructor
  · intro heq
    have h0 : 0 < (blockWord p d).length := by
      rw [hlen]; exact Nat.mul_pos hd hp
    have h0' : 0 < (rotLeft (blockWord p d) k).length := by
      rw [rotLeft_length]; exact h0
    have hget : (rotLeft (blockWord p d) k)[0]'h0' = (blockWord p d)[0]'h0 := by
      simp [heq]
    rw [rotLeft_getElem (blockWord p d) k 0 h0',
        blockWord_getElem p d hp ((0 + k) % (blockWord p d).length) (Nat.mod_lt _ h0),
        blockWord_getElem p d hp 0 h0] at hget
    simp only [Nat.zero_add, Nat.zero_mod, beq_self_eq_true, beq_iff_eq] at hget
    rw [hlen] at hget
    have hdvd : p ∣ d * p := ⟨d, Nat.mul_comm d p⟩
    rw [Nat.mod_mod_of_dvd k hdvd] at hget
    exact hget
  · intro hmod
    apply List.ext_getElem (rotLeft_length (blockWord p d) k)
    intro i hi1 hi2
    rw [rotLeft_getElem (blockWord p d) k i hi1,
        blockWord_getElem p d hp ((i + k) % (blockWord p d).length) (by
          rw [rotLeft_length] at hi1
          exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi1)),
        blockWord_getElem p d hp i hi2]
    rw [hlen]
    have hdvd : p ∣ d * p := ⟨d, Nat.mul_comm d p⟩
    rw [Nat.mod_mod_of_dvd (i + k) hdvd, Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod]

theorem rotCount_blockWord (p d : Nat) (hp : 1 ≤ p) (hd : 1 ≤ d) :
    rotCount (blockWord p d) = d := by
  have hpred : (fun k => rotLeft (blockWord p d) k == blockWord p d) = (fun k => k % p == 0) := by
    funext k
    by_cases h : k % p = 0
    · simp [(blockWord_rotLeft_iff p d hp hd k).mpr h, h]
    · have hneq : rotLeft (blockWord p d) k ≠ blockWord p d :=
        fun heq => h ((blockWord_rotLeft_iff p d hp hd k).mp heq)
      have b1 : (rotLeft (blockWord p d) k == blockWord p d) = false := beq_false_of_ne hneq
      have b2 : (k % p == 0) = false := beq_false_of_ne h
      rw [b1, b2]
  rw [rotCount, hpred, blockWord_length p d hp]
  exact filter_range_mod_zero d p hp

/-- Main theorem (OEIS A138904 conjecture): for every length `n ≥ 1`,
    the realizable rotational symmetry counts of valid length-`n` binary expansions
    are precisely the positive divisors `d ∣ n`. -/
theorem a138904_conjecture (n d : Nat) (hn : 1 ≤ n) :
    (∃ w : List Bool, ValidBinWord n w ∧ rotCount w = d) ↔ 1 ≤ d ∧ d ∣ n := by
  constructor
  · rintro ⟨w, ⟨hlen, _⟩, rfl⟩
    have hn' : 1 ≤ w.length := hlen ▸ hn
    have ⟨hpos, hdvd⟩ := rotCount_dvd hn'
    rw [hlen] at hdvd
    exact ⟨hpos, hdvd⟩
  · rintro ⟨hd, p, hnp⟩
    have hp : 1 ≤ p := by
      cases p with
      | zero => simp at hnp; omega
      | succ _ => omega
    refine ⟨blockWord p d, ⟨?_, ?_⟩, rotCount_blockWord p d hp hd⟩
    · rw [blockWord_length p d hp, ← hnp]
    · obtain ⟨rest, hrest⟩ := blockWord_head p d hd
      simp [hrest]

end OeisA138904
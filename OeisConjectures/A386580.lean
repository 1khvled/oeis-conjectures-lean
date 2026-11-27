/-!
# OEIS A386580 — Complete Proof of Gus Wiseman's Distinct Run-Lengths Equivalence

Conjecture (OEIS A386580, Aug 2025):
  A normal multiset of size `n` has a permutation with all distinct run lengths
  if and only if it has a pairwise-disjoint family of strict integer partitions,
  one of each multiplicity.

Formalization (for multiplicity list `cs : List Nat`):
  - `runs π` groups `π` into maximal contiguous `(symbol, length)` blocks.
  - `HasDistinctRunPerm cs`: there exists a permutation `π` of `cs` with
    `NodupL (runLengths π)`.
  - `HasDisjointStrictParts cs`: there exists a list `parts` of length `cs.length`
    of positive integer lists such that `(nthL parts i).sum = nthZ cs i`
    and `NodupL parts.flatten` (each partition has distinct positive parts summing
    to the multiplicity and all partitions are pairwise disjoint).
  - Theorem `a386580_conjecture`: `HasDistinctRunPerm cs ↔ HasDisjointStrictParts cs`.
-/

namespace OeisA386580

/-- Decidable-friendly distinctness predicate on lists. -/
def NodupL : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NodupL xs

/-- Safe 0-default indexing for `List Nat` (never unfolded to `getElem?`). -/
def nthZ : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthZ xs i

/-- Safe `[]`-default indexing for `List (List Nat)`. -/
def nthL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthL xs i

/-- Decrement the `idx`-th element of `rs` by 1. -/
def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, 0 => (r - 1) :: rs
  | r :: rs, i + 1 => r :: decAt rs i

/-- Non-adjacent equal symbols condition. -/
def NoAdjacentEqual : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≠ y ∧ NoAdjacentEqual (y :: rest)

/-- Maximal contiguous `(symbol, run_length)` blocks of a list. -/
def runs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match runs xs with
    | [] => [(x, 1)]
    | (y, k) :: rest => if x == y then (y, k + 1) :: rest else (x, 1) :: (y, k) :: rest

def runLengths (xs : List Nat) : List Nat :=
  (runs xs).map Prod.snd

def expandRuns : List (Nat × Nat) → List Nat
  | [] => []
  | (sym, k) :: rest => List.replicate k sym ++ expandRuns rest

def IsPermOfCounts (cs π : List Nat) : Prop :=
  (∀ x ∈ π, x < cs.length) ∧ ∀ i, i < cs.length → π.count i = nthZ cs i

def HasDistinctRunPerm (cs : List Nat) : Prop :=
  ∃ π : List Nat, IsPermOfCounts cs π ∧ NodupL (runLengths π)

def HasDisjointStrictParts (cs : List Nat) : Prop :=
  ∃ parts : List (List Nat),
    parts.length = cs.length ∧
    (∀ i, i < cs.length →
      (∀ x ∈ nthL parts i, 0 < x) ∧ (nthL parts i).sum = nthZ cs i) ∧
    NodupL parts.flatten

theorem pigeonhole_merge_bound (r_k sum_others : Nat)
    (h_exceed : r_k > 1 + sum_others) : r_k - 1 > sum_others := by
  omega

theorem merge_sums_strictly_increasing (a : Nat → Nat) (r : Nat)
    (hpos : ∀ k, 0 < a k) (hmono : ∀ i j, i < j → a i < a j)
    (i j : Nat) (_hi : i < r) (_hj : j < r) (hij : i < j) :
    a r < a i + a r ∧ a i + a r < a j + a r := by
  have h1 : a i < a j := hmono i j hij
  have h0 : 0 < a i := hpos i
  omega

private theorem nthZ_ge (xs : List Nat) {i : Nat} (hi : xs.length ≤ i) : nthZ xs i = 0 := by
  induction xs generalizing i with
  | nil => simp [nthZ]
  | cons _ rest ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [nthZ]
      exact ih (by simp only [List.length_cons] at hi; omega)

private theorem nthZ_le_sum (xs : List Nat) (i : Nat) : nthZ xs i ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simp [nthZ]
  | cons x rest ih =>
    cases i with
    | zero => simp only [nthZ, List.sum_cons]; omega
    | succ j =>
      simp only [nthZ, List.sum_cons]
      have := ih j
      omega

private theorem nthZ_add_le_sum (xs : List Nat) {i j : Nat}
    (hij : i ≠ j) : nthZ xs i + nthZ xs j ≤ xs.sum := by
  induction xs generalizing i j with
  | nil => simp [nthZ]
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [nthZ, List.sum_cons]
        have := nthZ_le_sum rest j'
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [nthZ, List.sum_cons]
        have := nthZ_le_sum rest i'
        omega
      | succ j' =>
        simp only [nthZ, List.sum_cons]
        have := ih (fun h => hij (congrArg Nat.succ h))
        omega

private theorem nthL_mem {parts : List (List Nat)} {i : Nat} (hi : i < parts.length) :
    nthL parts i ∈ parts := by
  induction parts generalizing i with
  | nil => simp at hi
  | cons P Ps ih =>
    cases i with
    | zero => simp [nthL]
    | succ j =>
      simp only [nthL]
      exact List.mem_cons_of_mem _ (ih (by simp only [List.length_cons] at hi; omega))

theorem totalCount_decAt (rs : List Nat) (i : Nat) (hi : i < rs.length)
    (hpos : 0 < nthZ rs i) :
    (decAt rs i).sum + 1 = rs.sum := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases i with
    | zero =>
      simp only [decAt, List.sum_cons, nthZ] at hpos ⊢
      omega
    | succ j =>
      simp only [decAt, List.sum_cons]
      have hj : j < rest.length := by simp only [List.length_cons] at hi; omega
      have hpos' : 0 < nthZ rest j := by simpa [nthZ] using hpos
      have := ih j hj hpos'
      omega

private theorem nthZ_decAt_eq (rs : List Nat) (i k : Nat) :
    nthZ (decAt rs i) k = if i == k then nthZ rs k - 1 else nthZ rs k := by
  induction rs generalizing i k with
  | nil => simp [decAt, nthZ]
  | cons r rest ih =>
    cases i with
    | zero =>
      cases k with
      | zero => simp [decAt, nthZ]
      | succ k' =>
        have hf : ((0 : Nat) == k' + 1) = false := rfl
        simp [decAt, nthZ, hf]
    | succ i' =>
      cases k with
      | zero =>
        have hf : (i' + 1 == 0) = false := rfl
        simp [decAt, nthZ, hf]
      | succ k' =>
        simpa [decAt, nthZ] using ih i' k'

private theorem decAt_length (rs : List Nat) (i : Nat) : (decAt rs i).length = rs.length := by
  induction rs generalizing i with
  | nil => simp [decAt]
  | cons r rest ih =>
    cases i with
    | zero => simp [decAt]
    | succ j => simp [decAt, ih]

private theorem nodupL_append {xs ys : List Nat}
    (hx : NodupL xs) (hy : NodupL ys) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    NodupL (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons x rest ih =>
    rcases hx with ⟨hxnot, hxrest⟩
    refine ⟨?_, ih hxrest (fun a ha => hdisj a (by simp [ha]))⟩
    intro hmem
    simp at hmem
    rcases hmem with h1 | h2
    · exact hxnot h1
    · exact hdisj x (by simp) h2

private theorem nodupL_append_iff {xs ys : List Nat} :
    NodupL (xs ++ ys) ↔ NodupL xs ∧ NodupL ys ∧ ∀ a ∈ xs, a ∉ ys := by
  constructor
  · intro h
    induction xs with
    | nil => exact ⟨trivial, h, fun _ hm => by simp at hm⟩
    | cons x rest ih =>
      rcases h with ⟨hnot, hrest⟩
      obtain ⟨h1, h2, hdisj⟩ := ih hrest
      refine ⟨⟨fun hm => hnot (by simp [hm]), h1⟩, h2, fun a ha ha2 => ?_⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hr
      · exact hnot (by simp [ha2])
      · exact hdisj a hr ha2
  · rintro ⟨hx, hy, hdisj⟩
    exact nodupL_append hx hy hdisj

private theorem nodupL_filter {p : Nat → Bool} {xs : List Nat} (hx : NodupL xs) :
    NodupL (xs.filter p) := by
  induction xs with
  | nil => simp [NodupL]
  | cons x rest ih =>
    rcases hx with ⟨hnot, hrest⟩
    by_cases hp : p x = true
    · simp only [List.filter_cons, hp, ↓reduceIte, NodupL]
      refine ⟨fun hmem => hnot (List.mem_filter.mp hmem).1, ih hrest⟩
    · have hf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest

private theorem nodupL_map_inj {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List Nat} (hx : NodupL xs) : NodupL (xs.map f) := by
  induction xs with
  | nil => simp [NodupL]
  | cons x rest ih =>
    rcases hx with ⟨hnot, hrest⟩
    refine ⟨?_, ih hrest⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hyf⟩ := hmem
    exact hnot ((hinj y x hyf) ▸ hy)

private theorem nodupL_range (n : Nat) : NodupL (List.range n) := by
  induction n with
  | zero => simp [NodupL]
  | succ n ih =>
    rw [List.range_succ]
    refine nodupL_append ih ⟨by simp, trivial⟩ (fun a ha hm => ?_)
    have := List.mem_range.mp ha
    simp only [List.mem_singleton] at hm
    omega

private def eraseFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseFirst x ys

private theorem eraseFirst_length {x : Nat} {ys : List Nat} (hx : x ∈ ys) :
    (eraseFirst x ys).length + 1 = ys.length := by
  induction ys with
  | nil => simp at hx
  | cons y rest ih =>
    by_cases heq : x = y
    · subst heq; simp [eraseFirst]
    · have hb : (x == y) = false := beq_false_of_ne heq
      have hrest : x ∈ rest := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h1
        · exact absurd rfl heq
        · exact h1
      simp only [eraseFirst, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hrest
      omega

private theorem mem_eraseFirst_of_ne {x y : Nat} {ys : List Nat} (hy : y ∈ ys) (hne : y ≠ x) :
    y ∈ eraseFirst x ys := by
  induction ys with
  | nil => simp at hy
  | cons z rest ih =>
    simp only [List.mem_cons] at hy
    by_cases heq : x = z
    · subst heq
      rcases hy with rfl | h1
      · exact absurd rfl hne
      · simpa [eraseFirst] using h1
    · have hb : (x == z) = false := beq_false_of_ne heq
      simp only [eraseFirst, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases hy with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (ih h1)

private theorem nodupL_length_le_of_subset {xs ys : List Nat}
    (hx : NodupL xs) (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    rcases hx with ⟨hnot, hrest⟩
    have hxys : x ∈ ys := hsub x (by simp)
    have hlen := eraseFirst_length hxys
    have hsub' : ∀ a ∈ rest, a ∈ eraseFirst x ys := by
      intro a ha
      exact mem_eraseFirst_of_ne (hsub a (by simp [ha])) (fun heq => hnot (heq ▸ ha))
    have := ih hrest hsub'
    simp only [List.length_cons]
    omega

private theorem pigeonhole_exists_not_mem {xs ys : List Nat}
    (hx : NodupL xs) (hlt : ys.length < xs.length) : ∃ a ∈ xs, a ∉ ys := by
  induction xs generalizing ys with
  | nil => simp at hlt
  | cons x rest ih =>
    by_cases hxys : x ∈ ys
    · have hlen := eraseFirst_length hxys
      have hlt' : (eraseFirst x ys).length < rest.length := by
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨a, ha1, ha2⟩ := ih hx.2 hlt'
      refine ⟨a, by simp [ha1], fun hays => ?_⟩
      have hne : a ≠ x := fun heq => hx.1 (heq ▸ ha1)
      exact ha2 (mem_eraseFirst_of_ne hays hne)
    · exact ⟨x, by simp, hxys⟩

-- ---------------------------------------------------------------------------
-- Properties of `runs` and `expandRuns`
-- ---------------------------------------------------------------------------

private theorem runs_head_eq (x : Nat) (xs : List Nat) :
    ∃ k rest, runs (x :: xs) = (x, k + 1) :: rest := by
  simp only [runs]
  cases h : runs xs with
  | nil => exact ⟨0, [], rfl⟩
  | cons p ps =>
    rcases p with ⟨y, k⟩
    by_cases heq : x = y
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨k, ps, rfl⟩
    · have hb : (x == y) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨0, (y, k) :: ps, rfl⟩

private theorem runs_props (xs : List Nat) :
    (∀ b ∈ runs xs, 0 < b.2) ∧
    (∀ L, (∀ x ∈ xs, x < L) → ∀ b ∈ runs xs, b.1 < L) ∧
    NoAdjacentEqual ((runs xs).map Prod.fst) := by
  induction xs with
  | nil => simp [runs, NoAdjacentEqual]
  | cons x rest ih =>
    rcases ih with ⟨hpos, hlt, hno⟩
    cases h : runs rest with
    | nil =>
      simp only [runs, h, List.mem_singleton, List.map_cons, List.map_nil, NoAdjacentEqual]
      refine ⟨?_, ?_, trivial⟩
      · rintro b rfl; simp
      · intro L hL b hb; subst hb; exact hL x (by simp)
    | cons p ps =>
      rcases p with ⟨y, k⟩
      simp only [runs, h]
      by_cases heq : x = y
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hps
          · simp
          · exact hpos b (by rw [h]; exact List.mem_cons_of_mem _ hps)
        · intro L hL b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hps
          · exact hL x (by simp)
          · exact hlt L (fun z hz => hL z (by simp [hz])) b (by rw [h]; exact List.mem_cons_of_mem _ hps)
        · simpa [h] using hno
      · have hb : (x == y) = false := beq_false_of_ne heq
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro b hmem
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | h1
          · simp
          · exact hpos b (by rw [h]; exact h1)
        · intro L hL b hmem
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | h1
          · exact hL x (by simp)
          · exact hlt L (fun z hz => hL z (by simp [hz])) b (by rw [h]; exact h1)
        · simp only [List.map_cons, NoAdjacentEqual]
          exact ⟨heq, by simpa [h] using hno⟩

private theorem runs_count (xs : List Nat) (i : Nat) :
    (((runs xs).filter (fun b => b.1 == i)).map Prod.snd).sum = xs.count i := by
  induction xs with
  | nil => simp [runs]
  | cons x rest ih =>
    cases h : runs rest with
    | nil =>
      have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons z zs =>
          obtain ⟨k, ps, hne⟩ := runs_head_eq z zs
          rw [h] at hne; cases hne
      subst hnil
      simp only [runs, List.filter_cons, List.filter_nil, List.count_cons, List.count_nil]
      by_cases hxi : x = i
      · subst hxi; simp
      · have hb : (x == i) = false := beq_false_of_ne hxi
        simp [hb]
    | cons p ps =>
      rcases p with ⟨y, k⟩
      simp only [runs, h, List.count_cons]
      by_cases heq : x = y
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [h] at ih
        by_cases hxi : x = i
        · subst hxi
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons] at ih ⊢
          omega
        · have hb : (x == i) = false := beq_false_of_ne hxi
          simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          simp only [Nat.add_zero]
          exact ih
      · have hxy : (x == y) = false := beq_false_of_ne heq
        simp only [hxy, Bool.false_eq_true, ↓reduceIte]
        have hstep : ((((x, 1) :: (y, k) :: ps).filter (fun b => b.1 == i)).map Prod.snd).sum =
            (if x == i then 1 else 0) + (((runs rest).filter (fun b => b.1 == i)).map Prod.snd).sum := by
          rw [h, List.filter_cons]
          by_cases hxi : x = i
          · subst hxi; simp
          · have hb : (x == i) = false := beq_false_of_ne hxi
            simp [hb]
        rw [hstep, ih]
        by_cases hxi : x = i
        · subst hxi; simp; omega
        · have hb : (x == i) = false := beq_false_of_ne hxi
          simp [hb]

private theorem runs_replicate_cons (k : Nat) (x : Nat) (ys : List Nat)
    (hhead : ∀ y m tail, runs ys = (y, m) :: tail → x ≠ y) :
    runs (List.replicate (k + 1) x ++ ys) = (x, k + 1) :: runs ys := by
  induction k with
  | zero =>
    simp only [List.replicate, List.cons_append, List.nil_append, runs]
    cases h : runs ys with
    | nil => rfl
    | cons p ps =>
      rcases p with ⟨y, m⟩
      have hne := hhead y m ps h
      have hb : (x == y) = false := beq_false_of_ne hne
      simp [hb]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    show runs (x :: (List.replicate (k + 1) x ++ ys)) = (x, k + 2) :: runs ys
    simp only [runs, ih]
    cases runs ys <;> simp

private theorem runs_expandRuns (bs : List (Nat × Nat))
    (hpos : ∀ b ∈ bs, 0 < b.2) (hno : NoAdjacentEqual (bs.map Prod.fst)) :
    runs (expandRuns bs) = bs := by
  induction bs with
  | nil => simp [expandRuns, runs]
  | cons b rest ih =>
    rcases b with ⟨x, k⟩
    have hk : 0 < k := hpos (x, k) (by simp)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have hpos' : ∀ c ∈ rest, 0 < c.2 := fun c hc => hpos c (by simp [hc])
    have hno' : NoAdjacentEqual (rest.map Prod.fst) := by
      cases rest with
      | nil => simp [NoAdjacentEqual]
      | cons c cs => exact hno.2
    have ih' := ih hpos' hno'
    simp only [expandRuns]
    rw [runs_replicate_cons k' x (expandRuns rest) ?_, ih']
    intro y m tail hruns
    rw [ih'] at hruns
    cases rest with
    | nil => cases hruns
    | cons c cs =>
      cases hruns
      exact hno.1

private theorem expandRuns_count (bs : List (Nat × Nat)) (i : Nat) :
    (expandRuns bs).count i = ((bs.filter (fun b => b.1 == i)).map Prod.snd).sum := by
  induction bs with
  | nil => simp [expandRuns]
  | cons b rest ih =>
    rcases b with ⟨x, k⟩
    simp only [expandRuns, List.count_append, List.count_replicate, List.filter_cons]
    by_cases hxi : x = i
    · subst hxi
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have hb1 : (x == i) = false := beq_false_of_ne hxi
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]

private theorem expandRuns_mem (bs : List (Nat × Nat)) {L : Nat}
    (hlt : ∀ b ∈ bs, b.1 < L) : ∀ x ∈ expandRuns bs, x < L := by
  induction bs with
  | nil => simp [expandRuns]
  | cons b rest ih =>
    rcases b with ⟨y, k⟩
    intro x hx
    simp only [expandRuns, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx'
    · exact hlt (x, k) (by simp)
    · exact ih (fun c hc => hlt c (by simp [hc])) x hx'

-- ---------------------------------------------------------------------------
-- Forward direction: HasDistinctRunPerm → HasDisjointStrictParts
-- ---------------------------------------------------------------------------

private theorem nodupL_snd_eq {bs : List (Nat × Nat)} (hnd : NodupL (bs.map Prod.snd)) :
    ∀ b ∈ bs, ∀ c ∈ bs, b.2 = c.2 → b = c := by
  induction bs with
  | nil => intro b hb; simp at hb
  | cons x rest ih =>
    rcases hnd with ⟨hnot, hrest⟩
    intro b hb c hc hsnd
    simp only [List.mem_cons] at hb hc
    rcases hb with rfl | hb' <;> rcases hc with rfl | hc'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨c, hc', hsnd.symm⟩) hnot
    · exact absurd (List.mem_map.mpr ⟨b, hb', hsnd⟩) hnot
    · exact ih hrest b hb' c hc' hsnd

private theorem nodupL_filter_snd {bs : List (Nat × Nat)} (p : Nat × Nat → Bool)
    (hnd : NodupL (bs.map Prod.snd)) : NodupL ((bs.filter p).map Prod.snd) := by
  induction bs with
  | nil => simp [NodupL]
  | cons b rest ih =>
    rcases hnd with ⟨hnot, hrest⟩
    by_cases hp : p b = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, NodupL]
      refine ⟨?_, ih hrest⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨c, hc, hce⟩ := hmem
      exact hnot (List.mem_map.mpr ⟨c, (List.mem_filter.mp hc).1, hce⟩)
    · have hf : p b = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest

private theorem nodupL_partition_by_idxs (bs : List (Nat × Nat))
    (hnd : NodupL (bs.map Prod.snd)) (idxs : List Nat) (hidx : NodupL idxs) :
    NodupL ((idxs.map (fun i => (bs.filter (fun b => b.1 == i)).map Prod.snd)).flatten) := by
  induction idxs with
  | nil => simp [NodupL]
  | cons i rest ih =>
    rcases hidx with ⟨hinot, hrest⟩
    simp only [List.map_cons, List.flatten_cons]
    refine nodupL_append (nodupL_filter_snd _ hnd) (ih hrest) ?_
    intro v hv1 hv2
    rw [List.mem_map] at hv1
    obtain ⟨b, hbF, rfl⟩ := hv1
    obtain ⟨hb_bs, hb_i⟩ := List.mem_filter.mp hbF
    rw [List.mem_flatten] at hv2
    obtain ⟨grp, hgrp, hvb⟩ := hv2
    rw [List.mem_map] at hgrp
    obtain ⟨j, hj, rfl⟩ := hgrp
    rw [List.mem_map] at hvb
    obtain ⟨c, hcF, hcv⟩ := hvb
    obtain ⟨hc_bs, hc_j⟩ := List.mem_filter.mp hcF
    have hbc : b = c := nodupL_snd_eq hnd b hb_bs c hc_bs hcv.symm
    have hij : i = j := by
      simp only [beq_iff_eq] at hb_i hc_j
      rw [← hb_i, hbc, hc_j]
    exact hinot (hij ▸ hj)

private theorem nthL_map_range (L : Nat) (f : Nat → List Nat) (i : Nat) (hi : i < L) :
    nthL ((List.range L).map f) i = f i := by
  have haux : ∀ b a i, i < b → nthL ((List.range' a b).map f) i = f (a + i) := by
    intro b
    induction b with
    | zero => intro a i hb; simp at hb
    | succ b ih =>
      intro a i hb
      simp only [List.range'_succ, List.map_cons]
      cases i with
      | zero => simp [nthL]
      | succ i' =>
        simp only [nthL]
        rw [ih (a + 1) i' (by omega)]
        congr 1; omega
  simpa [List.range_eq_range'] using haux L 0 i hi

private theorem forward_dir (cs : List Nat) :
    HasDistinctRunPerm cs → HasDisjointStrictParts cs := by
  rintro ⟨π, ⟨_hmem, hcnt⟩, hnodup⟩
  let parts := (List.range cs.length).map (fun i =>
    ((runs π).filter (fun b => b.1 == i)).map Prod.snd)
  refine ⟨parts, by simp [parts], ?_, ?_⟩
  · intro i hi
    have hget : nthL parts i = ((runs π).filter (fun b => b.1 == i)).map Prod.snd :=
      nthL_map_range cs.length _ i hi
    rw [hget]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨b, hbF, rfl⟩ := hx
      exact (runs_props π).1 b (List.mem_filter.mp hbF).1
    · rw [runs_count π i, hcnt i hi]
  · exact nodupL_partition_by_idxs (runs π) hnodup (List.range cs.length) (nodupL_range cs.length)

-- ---------------------------------------------------------------------------
-- Backward direction Step 1: Greedy Interleaving Lemma
-- ---------------------------------------------------------------------------

private def findEqIdx (target : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | r :: rest, idx => if 2 * r == target then some idx else findEqIdx target rest (idx + 1)

private theorem findEqIdx_some {target : Nat} {rs : List Nat} {idx q : Nat}
    (h : findEqIdx target rs idx = some q) :
    idx ≤ q ∧ q - idx < rs.length ∧ 2 * nthZ rs (q - idx) = target := by
  induction rs generalizing idx with
  | nil => simp [findEqIdx] at h
  | cons r rest ih =>
    simp only [findEqIdx] at h
    by_cases heq : 2 * r = target
    · have hb : (2 * r == target) = true := beq_iff_eq.mpr heq
      simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [nthZ, heq]
    · have hb : (2 * r == target) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      have hq : q - idx = (q - (idx + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hq]
      simpa [nthZ] using h3

private theorem findEqIdx_none {target : Nat} {rs : List Nat} {idx : Nat}
    (h : findEqIdx target rs idx = none) :
    ∀ j, j < rs.length → 2 * nthZ rs j ≠ target := by
  induction rs generalizing idx with
  | nil => intro j hj; simp at hj
  | cons r rest ih =>
    simp only [findEqIdx] at h
    by_cases heq : 2 * r = target
    · have hb : (2 * r == target) = true := beq_iff_eq.mpr heq
      simp [hb] at h
    · have hb : (2 * r == target) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      intro j hj
      cases j with
      | zero => simpa [nthZ] using heq
      | succ j' =>
        simp only [nthZ]
        exact ih h j' (by simp only [List.length_cons] at hj; omega)

private def findPosNe : Option Nat → List Nat → Nat → Option Nat
  | _, [], _ => none
  | prev, r :: rest, idx =>
    if decide (0 < r) && (prev != some idx) then some idx else findPosNe prev rest (idx + 1)

private theorem findPosNe_some {prev : Option Nat} {rs : List Nat} {idx j : Nat}
    (h : findPosNe prev rs idx = some j) :
    idx ≤ j ∧ j - idx < rs.length ∧ 0 < nthZ rs (j - idx) ∧ prev ≠ some j := by
  induction rs generalizing idx with
  | nil => simp [findPosNe] at h
  | cons r rest ih =>
    simp only [findPosNe] at h
    by_cases hc : decide (0 < r) = true ∧ (prev != some idx) = true
    · simp only [hc.1, hc.2, Bool.and_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hr : 0 < r := decide_eq_true_eq.mp hc.1
      have hne : prev ≠ some idx := by
        cases prev with
        | none => simp
        | some p => simp only [bne_iff_ne, ne_eq, Option.some.injEq] at hc ⊢; exact hc.2
      simp [nthZ, hr, hne]
    · have hf : (decide (0 < r) && (prev != some idx)) = false := by
        cases h1 : decide (0 < r) <;> cases h2 : (prev != some idx) <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      have hj : j - idx = (j - (idx + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_, h4⟩
      rw [hj]
      simpa [nthZ] using h3

private theorem findPosNe_none_sum {prev : Option Nat} {rs : List Nat} {idx : Nat}
    (h : findPosNe prev rs idx = none) :
    rs.sum ≤ match prev with
      | none => 0
      | some p => if idx ≤ p then nthZ rs (p - idx) else 0 := by
  induction rs generalizing idx with
  | nil => simp [nthZ]
  | cons r rest ih =>
    simp only [findPosNe] at h
    have hnot : ¬ (0 < r ∧ prev ≠ some idx) := by
      intro ⟨hpos, hne⟩
      have hb1 : decide (0 < r) = true := decide_eq_true hpos
      have hb2 : (prev != some idx) = true := by
        cases prev with
        | none => rfl
        | some p =>
          simp only [bne_iff_ne, ne_eq]
          intro heq
          exact hne heq
      simp [hb1, hb2] at h
    have hf : (decide (0 < r) && (prev != some idx)) = false := by
      cases h1 : decide (0 < r) <;> cases h2 : (prev != some idx) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    have ih' := ih h
    cases prev with
    | none =>
      have hr0 : r = 0 := by
        by_cases hp : 0 < r
        · exact absurd ⟨hp, by simp⟩ hnot
        · omega
      simp only [List.sum_cons, hr0, Nat.zero_add]
      exact ih'
    | some p =>
      by_cases hp_eq : p = idx
      · subst hp_eq
        simp only [List.sum_cons, Nat.le_refl, ↓reduceIte, Nat.sub_self, nthZ]
        have hlt : ¬ (p + 1 ≤ p) := by omega
        simp only [hlt, ↓reduceIte] at ih'
        omega
      · have hr0 : r = 0 := by
          by_cases hpos : 0 < r
          · exact absurd ⟨hpos, fun h1 => hp_eq (Option.some.inj h1)⟩ hnot
          · omega
        simp only [List.sum_cons, hr0, Nat.zero_add]
        by_cases hle : idx ≤ p
        · have hle' : idx + 1 ≤ p := by omega
          have hsub : p - idx = (p - (idx + 1)) + 1 := by omega
          simp only [hle, hle', ↓reduceIte] at ih' ⊢
          rw [hsub]
          simpa [nthZ] using ih'
        · have hle' : ¬ (idx + 1 ≤ p) := by omega
          simp only [hle, hle', ↓reduceIte] at ih' ⊢
          exact ih'

private theorem exists_interleaving_aux (T : Nat) :
    ∀ (rs : List Nat) (prev : Option Nat),
      rs.sum = T →
      (∀ i, 2 * nthZ rs i ≤ T + 1) →
      (∀ p, prev = some p → 2 * nthZ rs p ≤ T) →
      ∃ seq : List Nat,
        (∀ x ∈ seq, x < rs.length) ∧
        (∀ i, i < rs.length → seq.count i = nthZ rs i) ∧
        NoAdjacentEqual seq ∧
        (∀ p, prev = some p → seq.head? ≠ some p) := by
  induction T with
  | zero =>
    intro rs prev hsum _ _
    refine ⟨[], fun x hx => by simp at hx, ?_, trivial, fun _ _ => by simp⟩
    intro i _
    have hle := nthZ_le_sum rs i
    simp [List.count_nil]
    omega
  | succ T ih =>
    intro rs prev hsum hall hprev
    have hpick : ∃ j, j < rs.length ∧ 0 < nthZ rs j ∧ some j ≠ prev ∧
        (∀ i, 2 * nthZ (decAt rs j) i ≤ T + 1) ∧
        (2 * nthZ (decAt rs j) j ≤ T) := by
      cases hq : findEqIdx (T + 2) rs 0 with
      | some q =>
        obtain ⟨_, hqlt, hqeq⟩ := findEqIdx_some hq
        rw [Nat.sub_zero] at hqlt hqeq
        have hne : some q ≠ prev := by
          intro hpeq
          have hp := hprev q hpeq.symm
          omega
        refine ⟨q, hqlt, by omega, hne, ?_, ?_⟩
        · intro i
          rw [nthZ_decAt_eq]
          by_cases hqi : q = i
          · subst hqi; simp only [beq_self_eq_true, ↓reduceIte]; omega
          · have hb : (q == i) = false := beq_false_of_ne hqi
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            have htwo := nthZ_add_le_sum rs hqi
            omega
        · rw [nthZ_decAt_eq]
          simp only [beq_self_eq_true, ↓reduceIte]; omega
      | none =>
        have hnot_max := findEqIdx_none hq
        have hle_T1 : ∀ i, 2 * nthZ rs i ≤ T + 1 := by
          intro i
          by_cases hilt : i < rs.length
          · have h1 := hall i
            have h2 := hnot_max i hilt
            omega
          · have hz : nthZ rs i = 0 := nthZ_ge rs (by omega)
            omega
        cases hj : findPosNe prev rs 0 with
        | none =>
          have hns := findPosNe_none_sum hj
          exfalso
          cases prev with
          | none => simp at hns; omega
          | some p =>
            have hle0 := hprev p rfl
            simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hns
            omega
        | some j =>
          obtain ⟨_, hjlt, hjpos, hjne⟩ := findPosNe_some hj
          rw [Nat.sub_zero] at hjlt hjpos
          refine ⟨j, hjlt, hjpos, hjne.symm, ?_, ?_⟩
          · intro i
            rw [nthZ_decAt_eq]
            by_cases hji : j = i
            · subst hji; simp only [beq_self_eq_true, ↓reduceIte]; have := hle_T1 j; omega
            · have hb : (j == i) = false := beq_false_of_ne hji
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact hle_T1 i
          · rw [nthZ_decAt_eq]
            simp only [beq_self_eq_true, ↓reduceIte]
            have := hle_T1 j
            omega
    obtain ⟨j, hjlt, hjpos, hjne, hnextAll, hnextPrev⟩ := hpick
    have hsum' : (decAt rs j).sum = T := by
      have := totalCount_decAt rs j hjlt hjpos
      omega
    obtain ⟨tail, htail_mem, htail_cnt, htail_no, htail_head⟩ :=
      ih (decAt rs j) (some j) hsum' hnextAll (fun p hp => by cases hp; exact hnextPrev)
    refine ⟨j :: tail, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hjlt
      · exact decAt_length rs j ▸ htail_mem x hx'
    · intro i hi
      have hicnt := htail_cnt i (by rw [decAt_length]; exact hi)
      rw [nthZ_decAt_eq] at hicnt
      rw [List.count_cons, hicnt]
      by_cases hji : j = i
      · subst hji; simp; omega
      · have hb1 : (j == i) = false := beq_false_of_ne hji
        simp [hb1]
    · cases htail : tail with
      | nil => simp [NoAdjacentEqual]
      | cons y ys =>
        have hhead_ne : tail.head? ≠ some j := htail_head j rfl
        rw [htail] at hhead_ne htail_no
        have hne_jy : j ≠ y := fun heq => hhead_ne (by simp [heq])
        exact ⟨hne_jy, htail_no⟩
    · intro p hp
      simp only [List.head?, ne_eq, Option.some.injEq]
      intro hpeq
      exact hjne (by rw [hp, hpeq])

-- ---------------------------------------------------------------------------
-- Backward direction Step 2: Assign run lengths & Pigeonhole Merge Reduction
-- ---------------------------------------------------------------------------

private def popHeadAt : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | P :: Ps, 0 => P.tail :: Ps
  | P :: Ps, i + 1 => P :: popHeadAt Ps i

private def assignRuns : List Nat → List (List Nat) → List (Nat × Nat)
  | [], _ => []
  | c :: rest, parts =>
    (c, (nthL parts c).headD 0) :: assignRuns rest (popHeadAt parts c)

private theorem popHeadAt_length (parts : List (List Nat)) (c : Nat) :
    (popHeadAt parts c).length = parts.length := by
  induction parts generalizing c with
  | nil => simp [popHeadAt]
  | cons P Ps ih =>
    cases c with
    | zero => simp [popHeadAt]
    | succ c' => simp [popHeadAt, ih]

private theorem nthL_popHeadAt (parts : List (List Nat)) (c i : Nat) :
    nthL (popHeadAt parts c) i =
      if c == i then (nthL parts i).tail else nthL parts i := by
  induction parts generalizing c i with
  | nil => simp [popHeadAt, nthL]
  | cons P Ps ih =>
    cases c with
    | zero =>
      cases i with
      | zero => simp [popHeadAt, nthL]
      | succ i' =>
        have hf : ((0 : Nat) == i' + 1) = false := rfl
        simp [popHeadAt, nthL, hf]
    | succ c' =>
      cases i with
      | zero =>
        have hf : (c' + 1 == 0) = false := rfl
        simp [popHeadAt, nthL, hf]
      | succ i' => simpa [popHeadAt, nthL] using ih c' i'

private theorem flatten_popHeadAt_props (parts : List (List Nat)) (c : Nat)
    (hc : c < parts.length) (hne : nthL parts c ≠ []) (hnd : NodupL parts.flatten) :
    NodupL (popHeadAt parts c).flatten ∧
    (nthL parts c).headD 0 ∉ (popHeadAt parts c).flatten ∧
    ∀ a ∈ (popHeadAt parts c).flatten, a ∈ parts.flatten := by
  induction parts generalizing c with
  | nil => simp at hc
  | cons P Ps ih =>
    simp only [List.flatten_cons] at hnd ⊢
    obtain ⟨hndP, hndPs, hdisj⟩ := nodupL_append_iff.mp hnd
    cases c with
    | zero =>
      simp only [nthL] at hne ⊢
      cases hP : P with
      | nil => exact absurd hP hne
      | cons x xs =>
        rw [hP] at hndP hdisj
        rcases hndP with ⟨hx_xs, hnd_xs⟩
        simp only [popHeadAt, List.tail_cons, List.headD_cons, List.flatten_cons]
        refine ⟨nodupL_append hnd_xs hndPs (fun a ha => hdisj a (by simp [ha])), ?_, ?_⟩
        · intro hx
          simp only [List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hx_xs h1
          · exact hdisj x (by simp) h2
        · intro a ha
          simp only [List.mem_append] at ha ⊢
          rcases ha with h1 | h2
          · exact Or.inl (by simp [h1])
          · exact Or.inr h2
    | succ c' =>
      simp only [popHeadAt, List.flatten_cons, nthL] at hne ⊢
      have hc' : c' < Ps.length := by simp only [List.length_cons] at hc; omega
      obtain ⟨ih_nd, ih_not, ih_mem⟩ := ih c' hc' hne hndPs
      refine ⟨nodupL_append hndP ih_nd (fun a ha hpop => hdisj a ha (ih_mem a hpop)), ?_, ?_⟩
      · intro hmem
        simp only [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have hmem_Ps : (nthL Ps c').headD 0 ∈ Ps.flatten := by
            refine List.mem_flatten.mpr ⟨nthL Ps c', nthL_mem hc', ?_⟩
            cases hC : nthL Ps c' with
            | nil => exact absurd hC hne
            | cons z zs => simp
          exact hdisj _ h1 hmem_Ps
        · exact ih_not h2
      · intro a ha
        simp only [List.mem_append] at ha ⊢
        rcases ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (ih_mem a h2)

private theorem assignRuns_mem_flatten :
    ∀ (s : List Nat) (ps : List (List Nat)),
      (∀ x ∈ s, x < ps.length) →
      (∀ i, i < ps.length → s.count i = (nthL ps i).length) →
      NodupL ps.flatten →
      ∀ b ∈ assignRuns s ps, b.2 ∈ ps.flatten := by
  intro s
  induction s with
  | nil => intro ps _ _ _ b hm; simp [assignRuns] at hm
  | cons u us ihu =>
    intro ps hum huc hund b hm
    simp only [assignRuns, List.mem_cons] at hm
    have hu : u < ps.length := hum u (by simp)
    have hulen : 0 < (nthL ps u).length := by
      have := huc u hu
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at this
      omega
    have hune : nthL ps u ≠ [] := fun heq => by rw [heq] at hulen; simp at hulen
    rcases hm with rfl | hm'
    · refine List.mem_flatten.mpr ⟨nthL ps u, nthL_mem hu, ?_⟩
      cases hU : nthL ps u with
      | nil => exact absurd hU hune
      | cons z zs => simp
    · obtain ⟨hund', _, husub⟩ := flatten_popHeadAt_props ps u hu hune hund
      have hm_pop := ihu (popHeadAt ps u)
        (fun x hx => by rw [popHeadAt_length]; exact hum x (by simp [hx]))
        (fun i hi => by
          rw [popHeadAt_length] at hi
          rw [nthL_popHeadAt]
          have hci := huc i hi
          simp only [List.count_cons] at hci
          by_cases heq : u = i
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte] at hci ⊢
            cases hU : nthL ps u with
            | nil => exact absurd hU hune
            | cons z zs => simp only [hU, List.length_cons, List.tail_cons] at hci ⊢; omega
          · have hb1 : (u == i) = false := beq_false_of_ne heq
            simp only [hb1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hci ⊢
            exact hci)
        hund' b hm'
      exact husub b.2 hm_pop

private theorem assignRuns_props :
    ∀ (seq : List Nat) (parts : List (List Nat)),
      (∀ x ∈ seq, x < parts.length) →
      (∀ i, i < parts.length → seq.count i = (nthL parts i).length) →
      (∀ i, i < parts.length → ∀ x ∈ nthL parts i, 0 < x) →
      NodupL parts.flatten →
      (assignRuns seq parts).map Prod.fst = seq ∧
      (∀ b ∈ assignRuns seq parts, 0 < b.2 ∧ b.1 < parts.length) ∧
      NodupL ((assignRuns seq parts).map Prod.snd) ∧
      (∀ i, i < parts.length →
        (((assignRuns seq parts).filter (fun b => b.1 == i)).map Prod.snd).sum =
          (nthL parts i).sum) := by
  intro seq
  induction seq with
  | nil =>
    intro parts _ hcnt _ _
    refine ⟨rfl, fun _ hm => by simp [assignRuns] at hm, trivial, ?_⟩
    intro i hi
    have hlen : (nthL parts i).length = 0 := by simpa [List.count_nil] using (hcnt i hi).symm
    have hnil : nthL parts i = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil]
    simp [assignRuns]
  | cons c rest ih =>
    intro parts hmem hcnt hpos hnd
    have hc : c < parts.length := hmem c (by simp)
    have hclen : 0 < (nthL parts c).length := by
      have := hcnt c hc
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at this
      omega
    have hne : nthL parts c ≠ [] := fun heq => by rw [heq] at hclen; simp at hclen
    have hhead_pos : 0 < (nthL parts c).headD 0 := by
      cases hC : nthL parts c with
      | nil => exact absurd hC hne
      | cons x xs =>
        have hx : x ∈ nthL parts c := by rw [hC]; simp
        simpa using hpos c hc x hx
    obtain ⟨hnd', hnot_hd, _⟩ := flatten_popHeadAt_props parts c hc hne hnd
    have hmem' : ∀ x ∈ rest, x < (popHeadAt parts c).length := fun x hx => by
      rw [popHeadAt_length]; exact hmem x (by simp [hx])
    have hcnt' : ∀ i, i < (popHeadAt parts c).length → rest.count i = (nthL (popHeadAt parts c) i).length := by
      intro i hi
      rw [popHeadAt_length] at hi
      rw [nthL_popHeadAt]
      have hci := hcnt i hi
      simp only [List.count_cons] at hci
      by_cases heq : c = i
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at hci ⊢
        cases hC : nthL parts c with
        | nil => exact absurd hC hne
        | cons x xs => simp only [hC, List.length_cons, List.tail_cons] at hci ⊢; omega
      · have hb1 : (c == i) = false := beq_false_of_ne heq
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hci ⊢
        exact hci
    have hpos' : ∀ i, i < (popHeadAt parts c).length → ∀ x ∈ nthL (popHeadAt parts c) i, 0 < x := by
      intro i hi x hx
      rw [popHeadAt_length] at hi
      rw [nthL_popHeadAt] at hx
      by_cases heq : c = i
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at hx
        cases hC : nthL parts c with
        | nil => rw [hC] at hx; simp at hx
        | cons y ys =>
          rw [hC, List.tail_cons] at hx
          exact hpos c hc x (by rw [hC]; exact List.mem_cons_of_mem _ hx)
      · have hb : (c == i) = false := beq_false_of_ne heq
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
        exact hpos i hi x hx
    obtain ⟨ih_fst, ih_pos, ih_nd, ih_sum⟩ := ih (popHeadAt parts c) hmem' hcnt' hpos' hnd'
    have htail_in_flat := assignRuns_mem_flatten rest (popHeadAt parts c) hmem' hcnt' hnd'
    refine ⟨by simp [assignRuns, ih_fst], ?_, ?_, ?_⟩
    · intro b hb
      simp only [assignRuns, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact ⟨hhead_pos, hc⟩
      · have h2 := ih_pos b hb'
        rw [popHeadAt_length] at h2
        exact h2
    · simp only [assignRuns, List.map_cons, NodupL]
      refine ⟨?_, ih_nd⟩
      intro hmem2
      rw [List.mem_map] at hmem2
      obtain ⟨b, hb, hbe⟩ := hmem2
      exact hnot_hd (hbe ▸ htail_in_flat b hb)
    · intro i hi
      have hsi := ih_sum i (by rw [popHeadAt_length]; exact hi)
      rw [nthL_popHeadAt] at hsi
      simp only [assignRuns, List.filter_cons]
      by_cases heq : c = i
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at hsi ⊢
        cases hC : nthL parts c with
        | nil => exact absurd hC hne
        | cons y ys =>
          rw [hC] at hsi
          simp only [List.tail_cons, List.sum_cons, List.headD_cons] at hsi ⊢
          omega
      · have hb : (c == i) = false := beq_false_of_ne heq
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
        exact hsi

-- ---------------------------------------------------------------------------
-- Merge-to-balance induction for backward direction
-- ---------------------------------------------------------------------------

private def findUnbalanced (T : Nat) : List (List Nat) → Nat → Option Nat
  | [], _ => none
  | P :: Ps, idx => if decide (T + 2 ≤ 2 * P.length) then some idx else findUnbalanced T Ps (idx + 1)

private theorem findUnbalanced_some {T : Nat} {parts : List (List Nat)} {idx k : Nat}
    (h : findUnbalanced T parts idx = some k) :
    idx ≤ k ∧ k - idx < parts.length ∧ T + 2 ≤ 2 * (nthL parts (k - idx)).length := by
  induction parts generalizing idx with
  | nil => simp [findUnbalanced] at h
  | cons P Ps ih =>
    simp only [findUnbalanced] at h
    cases hdec : decide (T + 2 ≤ 2 * P.length) with
    | true =>
      simp only [hdec, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hc : T + 2 ≤ 2 * P.length := decide_eq_true_eq.mp hdec
      simp [nthL, hc]
    | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      have hk : k - idx = (k - (idx + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hk]
      simpa [nthL] using h3

private theorem findUnbalanced_none {T : Nat} {parts : List (List Nat)} {idx : Nat}
    (h : findUnbalanced T parts idx = none) :
    ∀ i, i < parts.length → 2 * (nthL parts i).length ≤ T + 1 := by
  induction parts generalizing idx with
  | nil => intro i hi; simp at hi
  | cons P Ps ih =>
    simp only [findUnbalanced] at h
    cases hdec : decide (T + 2 ≤ 2 * P.length) with
    | true => simp [hdec] at h
    | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h
      have hlt : ¬ (T + 2 ≤ 2 * P.length) := fun hc => by
        rw [decide_eq_true hc] at hdec
        cases hdec
      intro i hi
      cases i with
      | zero => simp [nthL]; omega
      | succ j =>
        simp only [nthL]
        exact ih h j (by simp only [List.length_cons] at hi; omega)

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem listMax_props {L : List Nat} (hne : L ≠ []) :
    listMax L ∈ L ∧ ∀ z ∈ L, z ≤ listMax L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases hxs : xs with
    | nil => simp [listMax]
    | cons y ys =>
      have hne' : y :: ys ≠ [] := by simp
      obtain ⟨hmem, hmax⟩ := ih (by rw [hxs]; exact hne')
      have hsub_mem : listMax xs ∈ y :: ys := by rw [← hxs]; exact hmem
      have hsub_max : ∀ z ∈ y :: ys, z ≤ listMax xs := by
        intro z hz; rw [← hxs] at hz; exact hmax z hz
      rw [show listMax (x :: y :: ys) = max x (listMax xs) by simp [listMax, hxs]]
      by_cases hle : x ≤ listMax xs
      · rw [Nat.max_eq_right hle]
        refine ⟨List.mem_cons_of_mem _ hsub_mem, fun z hz => ?_⟩
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hle
        · exact hsub_max z hz'
      · have hle' : listMax xs ≤ x := by omega
        rw [Nat.max_eq_left hle']
        refine ⟨by simp, fun z hz => ?_⟩
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact Nat.le_refl z
        · exact Nat.le_trans (hsub_max z hz') hle'

private theorem filter_not_mem (L : List Nat) (x : Nat) (hnot : x ∉ L) :
    L.filter (fun z => z != x) = L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have hax : a ≠ x := fun h => hnot (by simp [h])
    have hanot : x ∉ as := fun h => hnot (by simp [h])
    have hb : (a != x) = true := bne_iff_ne.mpr hax
    simp [hb, ih hanot]

private theorem filter_ne_props (L : List Nat) (hnd : NodupL L) (x : Nat) (hx : x ∈ L) :
    (L.filter (fun z => z != x)).length + 1 = L.length ∧
    (L.filter (fun z => z != x)).sum + x = L.sum ∧
    NodupL (L.filter (fun z => z != x)) ∧
    ∀ z, z ∈ L.filter (fun z => z != x) ↔ z ∈ L ∧ z ≠ x := by
  refine ⟨?_, ?_, nodupL_filter hnd, fun z => by simp [List.mem_filter, bne_iff_ne]⟩
  · induction L with
    | nil => simp at hx
    | cons y ys ih =>
      rcases hnd with ⟨hnot, hys⟩
      rw [List.mem_cons] at hx
      by_cases heq : y = x
      · subst heq
        have hb : (y != y) = false := by simp
        simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [filter_not_mem ys y hnot]
      · have hbx : (y != x) = true := bne_iff_ne.mpr heq
        have hx' : x ∈ ys := by
          rcases hx with rfl | h1
          · exact absurd rfl heq
          · exact h1
        have := ih hys hx'
        simp only [List.filter_cons, hbx, ↓reduceIte, List.length_cons]
        omega
  · induction L with
    | nil => simp at hx
    | cons y ys ih =>
      rcases hnd with ⟨hnot, hys⟩
      rw [List.mem_cons] at hx
      by_cases heq : y = x
      · subst heq
        have hb : (y != y) = false := by simp
        simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
        rw [filter_not_mem ys y hnot]
        omega
      · have hbx : (y != x) = true := bne_iff_ne.mpr heq
        have hx' : x ∈ ys := by
          rcases hx with rfl | h1
          · exact absurd rfl heq
          · exact h1
        have := ih hys hx'
        simp only [List.filter_cons, hbx, ↓reduceIte, List.sum_cons]
        omega

private def setAt : List (List Nat) → Nat → List Nat → List (List Nat)
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | P :: rest, k + 1, v => P :: setAt rest k v

private def otherFlatten : List (List Nat) → Nat → List Nat
  | [], _ => []
  | _ :: rest, 0 => rest.flatten
  | P :: rest, k + 1 => P ++ otherFlatten rest k

private theorem setAt_length (parts : List (List Nat)) (k : Nat) (v : List Nat) :
    (setAt parts k v).length = parts.length := by
  induction parts generalizing k with
  | nil => simp [setAt]
  | cons P rest ih =>
    cases k with
    | zero => simp [setAt]
    | succ k' => simp [setAt, ih]

private theorem nthL_setAt (parts : List (List Nat)) (k : Nat) (hk : k < parts.length)
    (v : List Nat) (i : Nat) :
    nthL (setAt parts k v) i = if k == i then v else nthL parts i := by
  induction parts generalizing k i with
  | nil => simp at hk
  | cons P rest ih =>
    cases k with
    | zero =>
      cases i with
      | zero => simp [setAt, nthL]
      | succ i' =>
        have hf : ((0 : Nat) == i' + 1) = false := rfl
        simp [setAt, nthL, hf]
    | succ k' =>
      have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
      cases i with
      | zero =>
        have hf : (k' + 1 == 0) = false := rfl
        simp [setAt, nthL, hf]
      | succ i' => simpa [setAt, nthL] using ih k' hk' i'

private theorem flatten_length_eq_sum_lengths (parts : List (List Nat)) :
    parts.flatten.length = (parts.map List.length).sum := by
  induction parts with
  | nil => simp
  | cons P rest ih => simp [List.flatten_cons, ih]

private theorem flatten_split_length (parts : List (List Nat)) (k : Nat) (hk : k < parts.length) :
    parts.flatten.length = (nthL parts k).length + (otherFlatten parts k).length := by
  induction parts generalizing k with
  | nil => simp at hk
  | cons P rest ih =>
    cases k with
    | zero => simp [List.flatten_cons, otherFlatten, nthL]
    | succ k' =>
      simp only [List.flatten_cons, otherFlatten, List.length_append, nthL]
      have := ih k' (by simp only [List.length_cons] at hk; omega)
      omega

private theorem otherFlatten_sub_flatten (rest : List (List Nat)) (k : Nat)
    (b : Nat) (hb : b ∈ otherFlatten rest k) : b ∈ rest.flatten := by
  induction rest generalizing k with
  | nil => simp [otherFlatten] at hb
  | cons Q qs ihq =>
    cases k with
    | zero =>
      simp only [List.flatten_cons, List.mem_append]
      exact Or.inr hb
    | succ j' =>
      simp only [otherFlatten, List.mem_append, List.flatten_cons] at hb ⊢
      rcases hb with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ihq j' h2)

private theorem flatten_split_nodup (parts : List (List Nat)) (k : Nat) (hk : k < parts.length)
    (hnd : NodupL parts.flatten) :
    NodupL (nthL parts k) ∧ NodupL (otherFlatten parts k) ∧
    ∀ a ∈ nthL parts k, a ∉ otherFlatten parts k := by
  induction parts generalizing k with
  | nil => simp at hk
  | cons P rest ih =>
    simp only [List.flatten_cons] at hnd
    obtain ⟨hP, hrest, hdisj⟩ := nodupL_append_iff.mp hnd
    cases k with
    | zero => exact ⟨hP, hrest, hdisj⟩
    | succ k' =>
      have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
      obtain ⟨ih1, ih2, ih3⟩ := ih k' hk' hrest
      refine ⟨ih1, nodupL_append hP ih2 (fun a ha hmem => hdisj a ha (otherFlatten_sub_flatten rest k' a hmem)),
        fun a ha hmem => ?_⟩
      simp only [otherFlatten, List.mem_append, nthL] at hmem ha
      rcases hmem with h1 | h2
      · have hpk : nthL rest k' ⊆ rest.flatten := fun z hz =>
          List.mem_flatten.mpr ⟨nthL rest k', nthL_mem hk', hz⟩
        exact hdisj a h1 (hpk ha)
      · exact ih3 a ha h2

private theorem flatten_setAt_sub (parts : List (List Nat)) (k : Nat) (hk : k < parts.length)
    (v : List Nat) (b : Nat) (hb : b ∈ (setAt parts k v).flatten) :
    b ∈ v ∨ b ∈ otherFlatten parts k := by
  induction parts generalizing k with
  | nil => simp at hk
  | cons Q qs ihq =>
    cases k with
    | zero =>
      simp only [setAt, List.flatten_cons, List.mem_append, otherFlatten] at hb ⊢
      exact hb
    | succ j' =>
      have hj' : j' < qs.length := by simp only [List.length_cons] at hk; omega
      simp only [setAt, List.flatten_cons, List.mem_append, otherFlatten] at hb ⊢
      rcases hb with h1 | h2
      · exact Or.inr (Or.inl h1)
      · rcases ihq j' hj' h2 with h2a | h2b
        · exact Or.inl h2a
        · exact Or.inr (Or.inr h2b)

private theorem flatten_setAt_nodup (parts : List (List Nat)) (k : Nat) (hk : k < parts.length)
    (v : List Nat) (hv : NodupL v)
    (hnd_other : NodupL (otherFlatten parts k))
    (hdisj : ∀ a ∈ v, a ∉ otherFlatten parts k) :
    NodupL (setAt parts k v).flatten := by
  induction parts generalizing k with
  | nil => simp at hk
  | cons P rest ih =>
    cases k with
    | zero =>
      simp only [setAt, List.flatten_cons]
      exact nodupL_append hv hnd_other hdisj
    | succ k' =>
      have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
      simp only [setAt, List.flatten_cons, otherFlatten] at hnd_other hdisj ⊢
      obtain ⟨hP, hoth, hP_oth⟩ := nodupL_append_iff.mp hnd_other
      have ih' := ih k' hk' hoth (fun a ha hm => hdisj a ha (by simp [hm]))
      refine nodupL_append hP ih' (fun a ha hm => ?_)
      rcases flatten_setAt_sub rest k' hk' v a hm with hav | haoth
      · exact hdisj a hav (by simp [ha])
      · exact hP_oth a ha haoth

private theorem flatten_setAt_length (parts : List (List Nat)) (k : Nat) (hk : k < parts.length)
    (v : List Nat) :
    (setAt parts k v).flatten.length = v.length + (otherFlatten parts k).length := by
  induction parts generalizing k with
  | nil => simp at hk
  | cons P rest ih =>
    cases k with
    | zero => simp [setAt, List.flatten_cons, otherFlatten]
    | succ k' =>
      simp only [setAt, List.flatten_cons, List.length_append, otherFlatten]
      have := ih k' (by simp only [List.length_cons] at hk; omega)
      omega

private theorem nthL_ge (parts : List (List Nat)) {i : Nat} (hi : parts.length ≤ i) : nthL parts i = [] := by
  induction parts generalizing i with
  | nil => rfl
  | cons _ rest ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [nthL]
      exact ih (by simp only [List.length_cons] at hi; omega)

private theorem nthZ_map_length (parts : List (List Nat)) (i : Nat) :
    nthZ (parts.map List.length) i = (nthL parts i).length := by
  induction parts generalizing i with
  | nil => simp [nthZ, nthL]
  | cons P rest ih =>
    cases i with
    | zero => simp [nthZ, nthL]
    | succ j => simpa [nthZ, nthL] using ih j

private theorem backward_dir_bounded (cs : List Nat) (N : Nat) :
    ∀ parts : List (List Nat),
      parts.length = cs.length →
      parts.flatten.length ≤ N →
      (∀ i, i < cs.length →
        (∀ x ∈ nthL parts i, 0 < x) ∧ (nthL parts i).sum = nthZ cs i) →
      NodupL parts.flatten →
      HasDistinctRunPerm cs := by
  induction N with
  | zero =>
    intro parts hlen hT hparts _
    have hflat0 : parts.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨[], ⟨fun _ hx => by simp at hx, ?_⟩, trivial⟩
    intro i hi
    have hpi : nthL parts i = [] := by
      have hi' : i < parts.length := hlen ▸ hi
      cases hP : nthL parts i with
      | nil => rfl
      | cons a _ =>
        have hmem_self : a ∈ nthL parts i := hP ▸ List.mem_cons_self
        have hm := List.mem_flatten.mpr ⟨nthL parts i, nthL_mem hi', hmem_self⟩
        rw [hflat0] at hm
        simp at hm
    have hcs := (hparts i hi).2
    rw [hpi] at hcs
    simp [List.count_nil, hcs.symm]
  | succ N ih =>
    intro parts hlen hleN hparts hnd
    let T := parts.flatten.length
    cases hu : findUnbalanced T parts 0 with
    | none =>
      have hbal := findUnbalanced_none hu
      let rs := parts.map List.length
      have hrs_len : rs.length = parts.length := by simp [rs]
      have hrs_sum : rs.sum = T := by
        dsimp only [T, rs]
        rw [flatten_length_eq_sum_lengths parts]
      have hall : ∀ i, 2 * nthZ rs i ≤ T + 1 := by
        intro i
        dsimp only [rs]
        rw [nthZ_map_length]
        by_cases hi : i < parts.length
        · exact hbal i hi
        · rw [nthL_ge parts (by omega)]
          simp
      obtain ⟨seq, hseq_mem, hseq_cnt, hseq_no, _⟩ :=
        exists_interleaving_aux T rs none hrs_sum hall (fun _ h => by cases h)
      rw [hrs_len] at hseq_mem hseq_cnt
      have hseq_cnt' : ∀ i, i < parts.length → seq.count i = (nthL parts i).length := by
        intro i hi
        have := hseq_cnt i hi
        dsimp only [rs] at this
        rw [nthZ_map_length] at this
        exact this
      have hpos' : ∀ i, i < parts.length → ∀ x ∈ nthL parts i, 0 < x := by
        intro i hi; exact (hparts i (hlen ▸ hi)).1
      obtain ⟨hfst, hposb, hndb, hsumb⟩ :=
        assignRuns_props seq parts hseq_mem hseq_cnt' hpos' hnd
      let bs := assignRuns seq parts
      let π := expandRuns bs
      refine ⟨π, ⟨?_, ?_⟩, ?_⟩
      · exact expandRuns_mem bs (fun b hb => hlen ▸ (hposb b hb).2)
      · intro i hi
        rw [expandRuns_count, hsumb i (hlen ▸ hi), (hparts i hi).2]
      · have hno_bs : NoAdjacentEqual (bs.map Prod.fst) := by simpa [bs, hfst] using hseq_no
        have hruns : runs π = bs := runs_expandRuns bs (fun b hb => (hposb b hb).1) hno_bs
        simpa [runLengths, hruns] using hndb
    | some k =>
      obtain ⟨_, hklt, hunbal⟩ := findUnbalanced_some hu
      rw [Nat.sub_zero] at hklt hunbal
      let pk := nthL parts k
      have hpk_ne : pk ≠ [] := by
        intro heq
        have heqlen : pk.length = 0 := by rw [heq]; rfl
        change T + 2 ≤ 2 * pk.length at hunbal
        omega
      obtain ⟨hm_mem, hm_le⟩ := listMax_props hpk_ne
      let m := listMax pk
      obtain ⟨hpk_nd, hoth_nd, hpk_disj⟩ := flatten_split_nodup parts k hklt hnd
      have hsplit_len := flatten_split_length parts k hklt
      let L1 := pk.filter (fun z => z != m)
      obtain ⟨hL1_len, hL1_sum, hL1_nd, hL1_mem⟩ := filter_ne_props pk hpk_nd m hm_mem
      let cands := L1.map (· + m)
      have hcands_nd : NodupL cands := nodupL_map_inj (fun a b h => by omega) hL1_nd
      have hcands_len : cands.length = pk.length - 1 := by
        simp only [cands, List.length_map]
        change L1.length + 1 = pk.length at hL1_len
        omega
      have hoth_lt : (otherFlatten parts k).length < cands.length := by
        change T = pk.length + (otherFlatten parts k).length at hsplit_len
        change T + 2 ≤ 2 * pk.length at hunbal
        omega
      obtain ⟨y, hy_cands, hy_not_oth⟩ := pigeonhole_exists_not_mem hcands_nd hoth_lt
      rw [List.mem_map] at hy_cands
      obtain ⟨x, hx_L1, rfl⟩ := hy_cands
      obtain ⟨hx_pk, hx_ne_m⟩ := (hL1_mem x).mp hx_L1
      have hx_pos : 0 < x := (hparts k (hlen ▸ hklt)).1 x hx_pk
      have hxm_not_pk : x + m ∉ pk := by
        intro hmem
        have := hm_le (x + m) hmem
        omega
      let L2 := L1.filter (fun z => z != x)
      obtain ⟨hL2_len, hL2_sum, hL2_nd, hL2_mem⟩ := filter_ne_props L1 hL1_nd x hx_L1
      let pk' := L2 ++ [x + m]
      have hpk'_nd : NodupL pk' := by
        refine nodupL_append hL2_nd ⟨by simp, trivial⟩ (fun a ha hm => ?_)
        simp only [List.mem_singleton] at hm
        have ha_pk : a ∈ pk := ((hL1_mem a).mp ((hL2_mem a).mp ha).1).1
        exact hxm_not_pk (hm ▸ ha_pk)
      have hpk'_disj : ∀ a ∈ pk', a ∉ otherFlatten parts k := by
        intro a ha
        simp only [pk', List.mem_append, List.mem_singleton] at ha
        rcases ha with ha2 | rfl
        · have ha_pk : a ∈ pk := ((hL1_mem a).mp ((hL2_mem a).mp ha2).1).1
          exact hpk_disj a ha_pk
        · exact hy_not_oth
      let parts' := setAt parts k pk'
      have hT' : parts'.flatten.length ≤ N := by
        change (setAt parts k pk').flatten.length ≤ N
        rw [flatten_setAt_length parts k hklt pk']
        change T = pk.length + (otherFlatten parts k).length at hsplit_len
        change T ≤ N + 1 at hleN
        have hpk'_len : pk'.length = L2.length + 1 := by simp [pk']
        change L2.length + 1 = L1.length at hL2_len
        change L1.length + 1 = pk.length at hL1_len
        change T + 2 ≤ 2 * pk.length at hunbal
        omega
      refine ih parts' (by rw [setAt_length, hlen]) hT' ?_
        (flatten_setAt_nodup parts k hklt pk' hpk'_nd hoth_nd hpk'_disj)
      intro i hi
      have hilt : k < parts.length := hklt
      change (∀ z ∈ nthL (setAt parts k pk') i, 0 < z) ∧ (nthL (setAt parts k pk') i).sum = nthZ cs i
      rw [nthL_setAt parts k hilt pk' i]
      by_cases hki : k = i
      · subst hki
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro z hz
          simp only [pk', List.mem_append, List.mem_singleton] at hz
          rcases hz with hz2 | rfl
          · have hz_pk : z ∈ pk := ((hL1_mem z).mp ((hL2_mem z).mp hz2).1).1
            exact (hparts k hi).1 z hz_pk
          · omega
        · simp only [pk', List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hsum_k := (hparts k hi).2
          change L2.sum + x = L1.sum at hL2_sum
          change L1.sum + m = pk.sum at hL1_sum
          change pk.sum = nthZ cs k at hsum_k
          omega
      · have hb : (k == i) = false := beq_false_of_ne hki
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hparts i hi

/-- Main equivalence theorem (OEIS A386580 conjecture):
    a normal multiset with multiplicities `cs` admits a permutation with all
    distinct run lengths if and only if it admits a pairwise-disjoint family of
    strict partitions of its multiplicities. -/
theorem a386580_conjecture (cs : List Nat) :
    HasDistinctRunPerm cs ↔ HasDisjointStrictParts cs := by
  constructor
  · exact forward_dir cs
  · rintro ⟨parts, hlen, hparts, hnd⟩
    exact backward_dir_bounded cs parts.flatten.length parts hlen (Nat.le_refl _) hparts hnd

end OeisA386580
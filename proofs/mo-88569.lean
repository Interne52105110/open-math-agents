import OMAStatements.S_mo_88569
import Mathlib

/-!
`durfeeUpTo f N` is the largest `k ≤ N` with `k ≤ f (k - 1)`; for a partition it is the unique
`q` with `q ≤ f i` for `i < q` and `f q ≤ q`. The cell description of `lamPlusParts` is a direct
unfolding, and the other facts of part 1 follow by case analysis and induction on sums.
For the conjugate, `i < conjParts f n j ↔ i < n ∧ j < f i` (induction on `n`); this gives part 2.
Part 3: a one-box extension `g` differs from `f` in one row only (the excesses `g i - f i` sum
to one), so it lies below `lamInnerParts f`, which lies below `lamPlusParts f p`.
Part 4: finite computations.
-/

open OMA.S_mo_88569 in
theorem OMA.solution : type_of% @OMA.S_mo_88569.main := by
  have anti : ∀ f : ℕ → ℕ, (∀ i, f (i + 1) ≤ f i) → ∀ i j, i ≤ j → f j ≤ f i :=
    fun f hf _ _ hij => antitone_nat_of_succ_le hf hij
  have hEq : ∀ a b : ℕ, (∀ i, i < a ↔ i < b) → a = b := fun a b h =>
    Nat.le_antisymm (Nat.le_of_not_lt fun hlt => lt_irrefl b ((h b).mp hlt))
      (Nat.le_of_not_lt fun hlt => lt_irrefl a ((h a).mpr hlt))
  have DU : ∀ f : ℕ → ℕ, (∀ i, f (i + 1) ≤ f i) → ∀ n, durfeeUpTo f n ≤ n ∧
      (∀ i, i < durfeeUpTo f n → durfeeUpTo f n ≤ f i) ∧
      (∀ k, durfeeUpTo f n < k → k ≤ n → f (k - 1) < k) := by
    intro f hf n
    induction n with
    | zero =>
      show 0 ≤ 0 ∧ (∀ i, i < 0 → 0 ≤ f i) ∧ (∀ k, 0 < k → k ≤ 0 → f (k - 1) < k)
      exact ⟨le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i), fun k hk1 hk2 => by omega⟩
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      by_cases h : n + 1 ≤ f n
      · have e : durfeeUpTo f (n + 1) = n + 1 := by rw [durfeeUpTo, if_pos h]
        rw [e]
        exact ⟨le_refl _, fun i hi => le_trans h (anti f hf i n (by omega)),
          fun k hk1 hk2 => by omega⟩
      · have e : durfeeUpTo f (n + 1) = durfeeUpTo f n := by rw [durfeeUpTo, if_neg h]
        rw [e]
        refine ⟨by omega, ih2, fun k hk1 hk2 => ?_⟩
        rcases Nat.lt_or_ge k (n + 1) with hk | hk
        · exact ih3 k hk1 (by omega)
        · have hkn : k = n + 1 := by omega
          subst hkn
          rw [Nat.add_sub_cancel]
          omega
  have UNIQ : ∀ f N, IsPartition f N → ∀ q, ((∀ i, i < q → q ≤ f i) ∧ f q ≤ q) →
      q = durfeeUpTo f N := by
    intro f N hP q hq
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨d1, d2, d3⟩ := DU f hP.1 N
    rcases lt_trichotomy q (durfeeUpTo f N) with h | h | h
    · have := d2 q h
      omega
    · exact h
    · by_cases hqN : q ≤ N
      · have h1 := d3 q h hqN
        have h2 := hq1 (q - 1) (by omega)
        omega
      · have h1 := hq1 N (by omega)
        have h2 := hP.2 N le_rfl
        omega
  have CHAR : ∀ f N, IsPartition f N →
      (∀ i, i < durfeeUpTo f N → durfeeUpTo f N ≤ f i) ∧ f (durfeeUpTo f N) ≤ durfeeUpTo f N ∧
        durfeeUpTo f N ≤ N := by
    intro f N hP
    obtain ⟨d1, d2, d3⟩ := DU f hP.1 N
    refine ⟨d2, ?_, d1⟩
    by_cases h : durfeeUpTo f N < N
    · have h1 := d3 (durfeeUpTo f N + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      omega
    · have h1 := hP.2 (durfeeUpTo f N) (by omega)
      omega
  have FF : ∀ f N, IsPartition f N → ∀ x,
      (x < durfeeUpTo f N ∧ durfeeUpTo f N ≤ f x) ∨
        (durfeeUpTo f N ≤ x ∧ f x ≤ durfeeUpTo f N) := by
    intro f N hP x
    obtain ⟨c1, c2, _⟩ := CHAR f N hP
    by_cases hx : x < durfeeUpTo f N
    · exact Or.inl ⟨hx, c1 x hx⟩
    · exact Or.inr ⟨by omega, le_trans (anti f hP.1 _ x (by omega)) c2⟩
  have STEP : ∀ f : ℕ → ℕ, (∀ i, f (i + 1) ≤ f i) → ∀ x, x = 0 ∨ f x ≤ f (x - 1) := by
    intro f hf x
    rcases Nat.eq_zero_or_pos x with h | h
    · exact Or.inl h
    · exact Or.inr (anti f hf (x - 1) x (by omega))
  have CELL : ∀ (g : ℕ → ℕ) (q i j : ℕ), j < lamPlusParts g q i ↔
      (i < q ∧ (j = 0 ∨ j - 1 < g i)) ∨ (i = q ∧ j ≤ q) ∨ (q < i ∧ j < g (i - 1)) := by
    intro g q i j
    unfold lamPlusParts
    split_ifs <;> constructor <;> intro h <;> omega
  have LPP : ∀ f N, IsPartition f N → IsPartition (lamPlusParts f (durfeeUpTo f N)) (N + 1) := by
    intro f N hP
    obtain ⟨p, hp⟩ : ∃ p, p = durfeeUpTo f N := ⟨_, rfl⟩
    rw [← hp]
    have hF := FF f N hP
    obtain ⟨_, _, c3⟩ := CHAR f N hP
    rw [← hp] at hF c3
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have h1 := hF i
      have h2 := hF (i + 1)
      have h3 := hP.1 i
      have h4 := STEP f hP.1 i
      unfold lamPlusParts
      rw [Nat.add_sub_cancel]
      split_ifs <;> omega
    · unfold lamPlusParts
      rw [if_neg (show ¬ (i < p) by omega), if_neg (show ¬ (i = p) by omega)]
      exact hP.2 (i - 1) (by omega)
  have CJstep : ∀ (f : ℕ → ℕ) n j, conjParts f n (j + 1) ≤ conjParts f n j := by
    intro f n j
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      show conjParts f n (j + 1) + (if j + 1 < f n then 1 else 0)
        ≤ conjParts f n j + (if j < f n then 1 else 0)
      split_ifs <;> omega
  have CJiff : ∀ f : ℕ → ℕ, (∀ i, f (i + 1) ≤ f i) → ∀ n j i,
      i < conjParts f n j ↔ (i < n ∧ j < f i) := by
    intro f hf n j
    induction n with
    | zero =>
      intro i
      exact ⟨fun h => absurd h (Nat.not_lt_zero i), fun h => absurd h.1 (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro i
      show i < conjParts f n j + (if j < f n then 1 else 0) ↔ _
      by_cases h : j < f n
      · rw [if_pos h]
        have hall : ∀ x, x < n → j < f x := fun x hx => lt_of_lt_of_le h (anti f hf x n hx.le)
        have hc : conjParts f n j = n := hEq _ _ (fun x => by
          rw [ih x]
          exact ⟨fun hx => hx.1, fun hx => ⟨hx, hall x hx⟩⟩)
        rw [hc]
        constructor
        · intro hi
          exact ⟨hi, lt_of_lt_of_le h (anti f hf i n (by omega))⟩
        · intro hi
          exact hi.1
      · rw [if_neg h, add_zero, ih i]
        constructor
        · intro hi
          exact ⟨by omega, hi.2⟩
        · intro hi
          refine ⟨?_, hi.2⟩
          by_contra hin
          have hin' : i = n := by omega
          rw [hin'] at hi
          exact h hi.2
  have CJzero : ∀ (f : ℕ → ℕ) n j, (∀ i, i < n → f i ≤ j) → conjParts f n j = 0 := by
    intro f n j h
    induction n with
    | zero => rfl
    | succ n ih =>
      show conjParts f n j + (if j < f n then 1 else 0) = 0
      rw [if_neg (show ¬ (j < f n) by have := h n (by omega); omega),
        ih (fun i hi => h i (by omega))]
  have LS : ∀ (h : ℕ → ℕ) n, sumUpTo h n = ∑ i ∈ Finset.range n, h i := by
    intro h n
    induction n with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro f N hP
    dsimp only
    obtain ⟨p, hp⟩ : ∃ p, p = durfeeUpTo f N := ⟨_, rfl⟩
    rw [← hp]
    obtain ⟨c1, c2, c3⟩ := CHAR f N hP
    rw [← hp] at c1 c2 c3
    have hLP := LPP f N hP
    rw [← hp] at hLP
    have h1 : ∀ i, i < p + 1 → p + 1 ≤ lamPlusParts f p i := by
      intro i hi
      unfold lamPlusParts
      split_ifs with h h'
      · have := c1 i h
        omega
      · omega
      · omega
    have h2 : lamPlusParts f p (p + 1) ≤ p + 1 := by
      unfold lamPlusParts
      rw [if_neg (show ¬ (p + 1 < p) by omega), if_neg (show ¬ (p + 1 = p) by omega),
        Nat.add_sub_cancel]
      omega
    have S1 : ∀ n, n ≤ p → sumUpTo (lamPlusParts f p) n = sumUpTo f n + n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        show sumUpTo (lamPlusParts f p) n + lamPlusParts f p n = sumUpTo f n + f n + (n + 1)
        rw [ih (by omega)]
        unfold lamPlusParts
        rw [if_pos (show n < p by omega)]
        ring
    have S2 : ∀ n, p ≤ n → sumUpTo (lamPlusParts f p) (n + 1) = sumUpTo f n + 2 * p + 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        show sumUpTo (lamPlusParts f p) p + lamPlusParts f p p = _
        rw [S1 p le_rfl]
        unfold lamPlusParts
        rw [if_neg (lt_irrefl p), if_pos rfl]
        ring
      | succ n hpn ih =>
        show sumUpTo (lamPlusParts f p) (n + 1) + lamPlusParts f p (n + 1)
          = sumUpTo f n + f n + 2 * p + 1
        rw [ih]
        unfold lamPlusParts
        rw [if_neg (show ¬ (n + 1 < p) by omega), if_neg (show ¬ (n + 1 = p) by omega),
          Nat.add_sub_cancel]
        ring
    exact ⟨⟨c1, c2⟩, fun q hq => (UNIQ f N hP q hq).trans hp.symm, hLP,
      fun i j => CELL f p i j, (UNIQ _ (N + 1) hLP (p + 1) ⟨h1, h2⟩).symm, S2 N c3⟩
  · -- Part 2
    intro f N hP
    dsimp only
    obtain ⟨p, hp⟩ : ∃ p, p = durfeeUpTo f N := ⟨_, rfl⟩
    rw [← hp]
    obtain ⟨c1, c2, c3⟩ := CHAR f N hP
    have hF := FF f N hP
    have hLP := LPP f N hP
    rw [← hp] at c1 c2 c3 hF hLP
    have CJ := CJiff f hP.1
    have hPc : IsPartition (conjParts f N) (f 0) :=
      ⟨fun j => CJstep f N j, fun j hj =>
        CJzero f N j (fun i _ => le_trans (anti f hP.1 0 i (Nat.zero_le i)) hj)⟩
    have hZ : ∀ x, x < N ∨ f x = 0 := by
      intro x
      by_cases hx : x < N
      · exact Or.inl hx
      · exact Or.inr (hP.2 x (by omega))
    refine ⟨hPc, fun i j => ?_, ?_, fun j => ?_⟩
    · show i < conjParts f N j ↔ j < f i
      rw [CJ N j i]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        by_contra hi
        have := hP.2 i (by omega)
        omega
    · refine (UNIQ _ (f 0) hPc p ⟨fun i hi => ?_, ?_⟩).symm
      · have h := (CJ N i (p - 1)).mpr ⟨by omega, by have := c1 (p - 1) (by omega); omega⟩
        omega
      · by_contra h
        rw [not_le] at h
        have := ((CJ N p p).mp h).2
        omega
    · apply hEq
      intro i
      have e1 := hF i
      have e2 := hF (i - 1)
      have e3 := hZ i
      have e4 := hZ (i - 1)
      rw [CELL, CJiff _ hLP.1 (N + 1) j i, CELL, CJ N j (i - 1), CJ N (j - 1) i]
      constructor <;> intro h <;> omega
  · -- Part 3
    intro f N hP
    dsimp only
    obtain ⟨p, hp⟩ : ∃ p, p = durfeeUpTo f N := ⟨_, rfl⟩
    rw [← hp]
    obtain ⟨c1, c2, c3⟩ := CHAR f N hP
    have hF := FF f N hP
    rw [← hp] at c1 c2 c3 hF
    have hInner : IsPartition (lamInnerParts f) (N + 1) := by
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have key : ∀ x, f x ≤ lamInnerParts f x ∧ (lamInnerParts f x = f x ∨
            (lamInnerParts f x = f x + 1 ∧ (x = 0 ∨ f x < f (x - 1)))) := by
          intro x
          rcases Nat.eq_zero_or_pos x with rfl | hx0 <;> unfold lamInnerParts <;> split_ifs <;> omega
        have k1 := key i
        have k2 := key (i + 1)
        rw [Nat.add_sub_cancel] at k2
        have h1 := hP.1 i
        omega
      · unfold lamInnerParts
        rw [if_neg (show ¬ (i = 0) by omega), hP.2 i (by omega), hP.2 (i - 1) (by omega),
          if_neg (lt_irrefl 0)]
    have hIP : SubDiag (lamInnerParts f) (lamPlusParts f p) := by
      intro i
      have h1 := hF i
      have h2 := STEP f hP.1 i
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> unfold lamInnerParts lamPlusParts <;>
        split_ifs <;> omega
    refine ⟨hInner, ⟨fun i => ?_, p, ?_⟩, hIP, fun g hg hfg hsum => ?_⟩
    · have h1 := hF i
      have h2 := STEP f hP.1 i
      unfold lamPlusParts
      split_ifs <;> omega
    · unfold lamPlusParts
      rw [if_neg (lt_irrefl p), if_pos rfl]
      omega
    · have hle : ∀ i, f i ≤ g i := hfg.1
      have hsumf : sumUpTo f (N + 1) = sumUpTo f N := by
        show sumUpTo f N + f N = _
        rw [hP.2 N le_rfl, add_zero]
      have hs : ∑ i ∈ Finset.range (N + 1), g i = ∑ i ∈ Finset.range (N + 1), f i + 1 := by
        rw [← LS g, ← LS f, hsum, hsumf]
      have e1 : ∑ i ∈ Finset.range (N + 1), g i = ∑ i ∈ Finset.range (N + 1), f i
          + ∑ i ∈ Finset.range (N + 1), (g i - f i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by have := hle i; omega)
      have hex : ∑ i ∈ Finset.range (N + 1), (g i - f i) = 1 := by omega
      have hone : ∀ a, a < N + 1 → g a - f a ≤ 1 := by
        intro a ha
        have h := Finset.single_le_sum (f := fun i => g i - f i) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.mpr ha)
        rw [hex] at h
        exact h
      have htwo : ∀ a b, a < N + 1 → b < N + 1 → a ≠ b → (g a - f a) + (g b - f b) ≤ 1 := by
        intro a b ha hb hab
        rw [← hex, ← Finset.sum_pair (f := fun i => g i - f i) hab]
        refine Finset.sum_le_sum_of_subset (fun x hx => ?_)
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      have hgi : ∀ i, g i ≤ lamInnerParts f i := by
        intro i
        by_cases hi : i < N + 1
        · have h1 := hone i hi
          have h2 := hle i
          unfold lamInnerParts
          by_cases h0 : i = 0
          · subst h0
            rw [if_pos rfl]
            omega
          · rw [if_neg h0]
            have h3 := hle (i - 1)
            have h4 := hg.1 (i - 1)
            rw [Nat.sub_add_cancel (by omega)] at h4
            have h5 := htwo i (i - 1) hi (by omega) (by omega)
            have h6 := anti f hP.1 (i - 1) i (by omega)
            split_ifs <;> omega
        · have := hg.2 i (by omega)
          omega
      exact ⟨hgi, fun i => le_trans (hgi i) (hIP i)⟩
  · -- Part 4
    refine ⟨fun k hk => ?_, ⟨by decide, fun i => ?_⟩, ?_⟩
    · have hPl : ∀ i, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i := by
        intro i
        rcases i with _ | _ | i <;> simp [lamPlusParts, singleRow, twoRow]
      have hIn : ∀ i, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i := by
        intro i
        have hk0 : 0 < k := hk
        rcases i with _ | _ | i
        · simp [lamInnerParts, singleRow, twoRow]
        · simp [lamInnerParts, singleRow, twoRow, hk0]
        · simp [lamInnerParts, singleRow, twoRow]
      refine ⟨?_, hPl, hIn, fun i => ?_, 1, ?_⟩
      · show (if 0 + 1 ≤ k then 0 + 1 else 0) = 1
        rw [if_pos (show 0 + 1 ≤ k by omega)]
      · rw [hIn i, hPl i]
        rcases i with _ | _ | i <;> simp [twoRow]
      · rw [hIn 1, hPl 1]
        simp [twoRow]
    · rcases i with _ | _ | _ | _ | i <;> simp [lamPlusParts, ex311, fourRow]
    · have hPl : ∀ i, lamPlusParts ex331 2 i = fourRow 4 4 3 1 i := by
        intro i
        rcases i with _ | _ | _ | _ | i <;> simp [lamPlusParts, ex331, fourRow]
      have hIn : ∀ i, lamInnerParts ex331 i = fourRow 4 3 2 1 i := by
        intro i
        rcases i with _ | _ | _ | _ | i <;> simp [lamInnerParts, ex331, fourRow]
      refine ⟨by decide, hPl, hIn, fun i => ?_, 1, ?_⟩
      · rw [hIn i, hPl i]
        rcases i with _ | _ | _ | _ | i <;> simp [fourRow]
      · rw [hIn 1, hPl 1]
        simp [fourRow]

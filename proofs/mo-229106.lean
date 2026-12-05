import OMAStatements.S_mo_229106
import Mathlib

/-!
`binom` is `Nat.choose`. Pascal's rule gives `pref d (j+1) = pref d j + 2 * count d j` and
`count (d+1) r = count d r + pref d r`; hence `pref d` is strictly increasing, and the counting
bounds follow by induction. The bisection `locate` keeps `f lo ≤ q < f hi` and halves the
interval, so after `r.size` steps it returns `j < r` with `pref d j ≤ q < pref d (j+1)`; such a `j`
is unique. Then `split` inverts `encodeStep`, and induction on the length shows that `sample`
and `rank` are inverse bijections between ranks below `count d r` and the ball.
-/

open OMA.S_mo_229106 in
theorem OMA.solution : type_of% @OMA.S_mo_229106.main := by
  have hbinom : ∀ n k, binom n k = n.choose k := by
    intro n k
    rw [binom, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
  have hpref_succ : ∀ d j, pref d (j+1) = pref d j + 2 * count d j := by
    intro d j
    simp only [pref, count, hbinom, Nat.choose_succ_succ', Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcount_succ : ∀ d r, count (d+1) r = count d r + pref d r := by
    intro d r
    have e1 : ∑ k ∈ Finset.range (d+1+1), 2^k * (d+1).choose k * r.choose k =
        ∑ k ∈ Finset.range (d+1), (2^(k+1) * d.choose k * r.choose (k+1) +
          2^(k+1) * d.choose (k+1) * r.choose (k+1)) + 1 := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        rw [Nat.choose_succ_succ']
        ring
      · simp only [pow_zero, Nat.choose_zero_right, mul_one]
    have e2 : ∑ k ∈ Finset.range (d+1+1), 2^k * d.choose k * r.choose k =
        ∑ k ∈ Finset.range (d+1), 2^(k+1) * d.choose (k+1) * r.choose (k+1) + 1 := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, mul_one]
    have e3 : ∑ k ∈ Finset.range (d+1+1), 2^k * d.choose k * r.choose k =
        ∑ k ∈ Finset.range (d+1), 2^k * d.choose k * r.choose k := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, mul_zero, zero_mul, add_zero]
    simp only [count, pref, hbinom]
    rw [e1, Finset.sum_add_distrib]
    omega
  have hcount0 : ∀ r, count 0 r = 1 := by
    intro r
    simp only [count, hbinom, zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right,
      mul_one]
  have hcount_pos : ∀ d r, 0 < count d r := by
    intro d r
    simp only [count, hbinom]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, mul_one]
    omega
  have hpref0 : ∀ d, pref d 0 = 0 := by
    intro d
    unfold pref
    exact Finset.sum_eq_zero fun k _ => by rw [hbinom 0 (k+1), Nat.choose_zero_succ, mul_zero]
  have hpref_mono : ∀ d, StrictMono (pref d) := fun d =>
    strictMono_nat_of_lt_succ fun j => by
      rw [hpref_succ]
      have := hcount_pos d j
      omega
  have hcount_mono : ∀ d r, count d r ≤ count d (r+1) := by
    intro d r
    simp only [count, hbinom]
    apply Finset.sum_le_sum
    intro k _
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k (Nat.le_succ r))
  have hpref_le : ∀ d r, pref d r ≤ 2 * r * count d r := by
    intro d r
    induction r with
    | zero => rw [hpref0]; exact Nat.zero_le _
    | succ r ih =>
      rw [hpref_succ]
      have h2 := Nat.mul_le_mul_left (2*(r+1)) (hcount_mono d r)
      nlinarith [h2, ih]
  have hcount_le : ∀ d r, count d r ≤ (2*r+1)^d := by
    intro d
    induction d with
    | zero => intro r; exact (hcount0 r).trans_le (pow_zero _).ge
    | succ d ih =>
      intro r
      rw [hcount_succ, pow_succ]
      have h1 := ih r
      have h2 := hpref_le d r
      nlinarith [h1, h2]
  have hsize : ∀ n : ℕ, n+1 ≤ 2^n.size ∧ 2^n.size < 2*(n+1) := by
    intro n
    refine ⟨Nat.lt_size_self n, ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.size_zero]
      norm_num
    · have h1 : 0 < n.size := Nat.size_pos.mpr h
      have h2 : 2^(n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
      have h3 : 2^n.size = 2 * 2^(n.size-1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
  have hloc : ∀ (f : ℕ → ℕ) (q fuel lo hi : ℕ), f lo ≤ q → q < f hi → lo < hi →
      hi - lo ≤ 2^fuel →
      f (locate f q fuel lo hi) ≤ q ∧ q < f (locate f q fuel lo hi + 1) ∧
        locate f q fuel lo hi < hi := by
    intro f q fuel
    induction fuel with
    | zero =>
      intro lo hi h1 h2 h3 h4
      rw [pow_zero] at h4
      have : hi = lo + 1 := by omega
      subst this
      simp only [locate]
      exact ⟨h1, h2, Nat.lt_succ_self _⟩
    | succ n ih =>
      intro lo hi h1 h2 h3 h4
      rw [pow_succ] at h4
      simp only [locate]
      split_ifs with h
      · have := ih ((lo+hi)/2) hi h h2 (by omega) (by omega)
        omega
      · have hlm : lo < (lo+hi)/2 := by
          by_contra hc
          apply h
          have : (lo+hi)/2 = lo := by omega
          rw [this]
          exact h1
        have := ih lo ((lo+hi)/2) h1 (by omega) hlm (by omega)
        omega
  have huniq : ∀ d j j' v, pref d j ≤ v → v < pref d (j+1) → pref d j' ≤ v →
      v < pref d (j'+1) → j = j' := by
    intro d j j' v h1 h2 h3 h4
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (hpref_mono d).monotone (show j+1 ≤ j' by omega)
      omega
    · have := (hpref_mono d).monotone (show j'+1 ≤ j by omega)
      omega
  have hspl0 : ∀ d r q, q < count d r → split d r q = (0, q, 1) := by
    intro d r q h
    simp only [split, if_pos h]
  have hgen : ∀ d r q, ¬ q < count d r → q < count d r + pref d r →
      ∃ j, j < r ∧ pref d j ≤ q - count d r ∧ q - count d r < pref d (j+1) ∧
        split d r q = (if q - count d r - pref d j < count d j then
          (((r-j:ℕ):ℤ), q - count d r - pref d j, r.size+3) else
          (-((r-j:ℕ):ℤ), q - count d r - pref d j - count d j, r.size+3)) := by
    intro d r q h0 h1
    have hp := hpref0 d
    have hr : 0 < r := by
      by_contra hr
      have : r = 0 := by omega
      subst this
      omega
    have hrs := Nat.lt_size_self r
    obtain ⟨a1, a2, a4⟩ := hloc (pref d) (q - count d r) r.size 0 r (by omega) (by omega) hr
      (by omega)
    exact ⟨_, a4, a1, a2, by simp only [split, if_neg h0]⟩
  have hsplP : ∀ d r j t, j < r → t < count d j →
      split d r (count d r + pref d j + t) = (((r-j:ℕ):ℤ), t, r.size+3) := by
    intro d r j t hj ht
    have hm := (hpref_mono d).monotone (show j+1 ≤ r by omega)
    rw [hpref_succ] at hm
    obtain ⟨j', -, a1, a2, hs⟩ := hgen d r (count d r + pref d j + t) (by omega) (by omega)
    have hjj : j' = j := huniq d j' j (count d r + pref d j + t - count d r) a1 a2 (by omega)
      (by rw [hpref_succ]; omega)
    rw [hs, hjj, if_pos (by omega), show count d r + pref d j + t - count d r - pref d j = t by omega]
  have hsplN : ∀ d r j t, j < r → t < count d j →
      split d r (count d r + pref d j + count d j + t) = (-((r-j:ℕ):ℤ), t, r.size+3) := by
    intro d r j t hj ht
    have hm := (hpref_mono d).monotone (show j+1 ≤ r by omega)
    rw [hpref_succ] at hm
    obtain ⟨j', -, a1, a2, hs⟩ :=
      hgen d r (count d r + pref d j + count d j + t) (by omega) (by omega)
    have hjj : j' = j := huniq d j' j (count d r + pref d j + count d j + t - count d r) a1 a2
      (by omega) (by rw [hpref_succ]; omega)
    rw [hs, hjj, if_neg (by omega),
      show count d r + pref d j + count d j + t - count d r - pref d j - count d j = t by omega]
  have hcost : ∀ d r q, (split d r q).2.2 ≤ r.size + 3 := by
    intro d r q
    simp only [split]
    split_ifs <;> dsimp only <;> omega
  have hsamp : ∀ d r q, sample (d+1) r q = ((split d r q).1 ::
      (sample d (r - (split d r q).1.natAbs) (split d r q).2.1).1,
      (split d r q).2.2 + (sample d (r - (split d r q).1.natAbs) (split d r q).2.1).2) :=
    fun _ _ _ => rfl
  have hw : ∀ (x : ℤ) xs, weight (x :: xs) = x.natAbs + weight xs := by
    intro x xs
    simp only [weight, List.map_cons, List.sum_cons]
  have hr : ∀ r (x : ℤ) xs, rank r (x :: xs) = encodeStep xs.length r x (rank (r - x.natAbs) xs) :=
    fun _ _ _ => rfl
  have he0 : ∀ d r t, encodeStep d r 0 t = t := by
    intro d r t
    rw [encodeStep, if_pos rfl]
  have heP : ∀ d r j t, j < r → encodeStep d r ((r-j:ℕ):ℤ) t = count d r + pref d j + t := by
    intro d r j t hj
    show (if ((r-j:ℕ):ℤ) = 0 then t else count d r + pref d (r - ((r-j:ℕ):ℤ).natAbs) +
      (if ((r-j:ℕ):ℤ) < 0 then count d (r - ((r-j:ℕ):ℤ).natAbs) else 0) + t) = _
    rw [if_neg (by omega), if_neg (by omega), Int.natAbs_natCast, show r - (r - j) = j by omega,
      Nat.add_zero]
  have heN : ∀ d r j t, j < r →
      encodeStep d r (-((r-j:ℕ):ℤ)) t = count d r + pref d j + count d j + t := by
    intro d r j t hj
    show (if (-((r-j:ℕ):ℤ)) = 0 then t else count d r + pref d (r - (-((r-j:ℕ):ℤ)).natAbs) +
      (if (-((r-j:ℕ):ℤ)) < 0 then count d (r - (-((r-j:ℕ):ℤ)).natAbs) else 0) + t) = _
    rw [if_neg (by omega), if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast,
      show r - (r - j) = j by omega]
  have hcostS : ∀ d r q, (sample d r q).2 ≤ d * (r.size + 3) := by
    intro d
    induction d with
    | zero => intro r q; exact Nat.zero_le _
    | succ d ih =>
      intro r q
      rw [hsamp]
      have h1 := hcost d r q
      have h2 := ih (r - (split d r q).1.natAbs) (split d r q).2.1
      have h3 := Nat.size_le_size (Nat.sub_le r (split d r q).1.natAbs)
      have h4 := Nat.mul_le_mul_left d (Nat.add_le_add_right h3 3)
      dsimp only
      nlinarith [h1, h2, h4]
  have hP : ∀ d r q, q < count d r → (sample d r q).1.length = d ∧
      weight (sample d r q).1 ≤ r ∧ rank r (sample d r q).1 = q := by
    intro d
    induction d with
    | zero =>
      intro r q hq
      rw [hcount0] at hq
      have : q = 0 := by omega
      subst this
      exact ⟨rfl, Nat.zero_le _, rfl⟩
    | succ d ih =>
      intro r q hq
      rw [hcount_succ] at hq
      by_cases h0 : q < count d r
      · obtain ⟨h1, h2, h3⟩ := ih r q h0
        have e : (sample (d+1) r q).1 = (0 : ℤ) :: (sample d r q).1 := by
          rw [hsamp, hspl0 d r q h0]
          rfl
        rw [e, List.length_cons, h1, hw, hr, h1, Int.natAbs_zero, Nat.sub_zero, he0, h3]
        exact ⟨rfl, by omega, rfl⟩
      · obtain ⟨j, hjr, a1, a2, hs⟩ := hgen d r q h0 hq
        rw [hpref_succ] at a2
        by_cases ha : q - count d r - pref d j < count d j
        · rw [if_pos ha] at hs
          obtain ⟨h1, h2, h3⟩ := ih j _ ha
          have e : (sample (d+1) r q).1 =
              ((r-j:ℕ):ℤ) :: (sample d j (q - count d r - pref d j)).1 := by
            rw [hsamp, hs]
            show ((r-j:ℕ):ℤ) :: (sample d (r - ((r-j:ℕ):ℤ).natAbs)
              (q - count d r - pref d j)).1 = _
            rw [Int.natAbs_natCast, show r - (r-j) = j by omega]
          rw [e, List.length_cons, h1, hw, hr, h1, Int.natAbs_natCast,
            show r - (r-j) = j by omega, h3, heP d r j _ hjr]
          exact ⟨rfl, by omega, by omega⟩
        · rw [if_neg ha] at hs
          have ha' : q - count d r - pref d j - count d j < count d j := by omega
          obtain ⟨h1, h2, h3⟩ := ih j _ ha'
          have e : (sample (d+1) r q).1 =
              (-((r-j:ℕ):ℤ)) :: (sample d j (q - count d r - pref d j - count d j)).1 := by
            rw [hsamp, hs]
            show (-((r-j:ℕ):ℤ)) :: (sample d (r - (-((r-j:ℕ):ℤ)).natAbs)
              (q - count d r - pref d j - count d j)).1 = _
            rw [Int.natAbs_neg, Int.natAbs_natCast, show r - (r-j) = j by omega]
          rw [e, List.length_cons, h1, hw, hr, h1, Int.natAbs_neg, Int.natAbs_natCast,
            show r - (r-j) = j by omega, h3, heN d r j _ hjr]
          exact ⟨rfl, by omega, by omega⟩
  have hQ : ∀ (xs : List ℤ) (r : ℕ), weight xs ≤ r →
      rank r xs < count xs.length r ∧ (sample xs.length r (rank r xs)).1 = xs := by
    intro xs
    induction xs with
    | nil => intro r _; exact ⟨hcount_pos 0 r, rfl⟩
    | cons x xs ih =>
      intro r hwr
      rw [hw] at hwr
      obtain ⟨ht, hs⟩ := ih (r - x.natAbs) (by omega)
      rw [hr, List.length_cons, hcount_succ]
      generalize rank (r - x.natAbs) xs = t at ht hs ⊢
      by_cases hx0 : x = 0
      · subst hx0
        rw [he0]
        rw [Int.natAbs_zero, Nat.sub_zero] at ht
        refine ⟨by omega, ?_⟩
        rw [hsamp, hspl0 _ _ _ ht]
        show (0:ℤ) :: (sample xs.length (r - (0:ℤ).natAbs) t).1 = 0 :: xs
        rw [hs]
      · rcases Int.natAbs_eq x with hx | hx
        · generalize x.natAbs = n at hx hwr ht hs
          subst hx
          obtain ⟨j, hj, rfl⟩ : ∃ j, j < r ∧ n = r - j := ⟨r - n, by omega, by omega⟩
          rw [show r - (r - j) = j by omega] at ht hs
          have hm := (hpref_mono xs.length).monotone (show j+1 ≤ r by omega)
          rw [hpref_succ] at hm
          rw [heP _ _ _ _ hj]
          refine ⟨by omega, ?_⟩
          rw [hsamp, hsplP _ _ _ _ hj ht]
          show ((r-j:ℕ):ℤ) :: (sample xs.length (r - ((r-j:ℕ):ℤ).natAbs) t).1 = _
          rw [Int.natAbs_natCast, show r - (r - j) = j by omega, hs]
        · generalize x.natAbs = n at hx hwr ht hs
          subst hx
          obtain ⟨j, hj, rfl⟩ : ∃ j, j < r ∧ n = r - j := ⟨r - n, by omega, by omega⟩
          rw [show r - (r - j) = j by omega] at ht hs
          have hm := (hpref_mono xs.length).monotone (show j+1 ≤ r by omega)
          rw [hpref_succ] at hm
          rw [heN _ _ _ _ hj]
          refine ⟨by omega, ?_⟩
          rw [hsamp, hsplN _ _ _ _ hj ht]
          show (-((r-j:ℕ):ℤ)) :: (sample xs.length (r - (-((r-j:ℕ):ℤ)).natAbs) t).1 = _
          rw [Int.natAbs_neg, Int.natAbs_natCast, show r - (r - j) = j by omega, hs]
  intro d r
  refine ⟨hcount_pos d r, hcount_le d r, ⟨?_, ?_⟩, hcostS d r, fun q hq => hP d r q hq, ?_⟩
  · have := hsize (count d r - 1)
    have := hcount_pos d r
    omega
  · have := hsize (count d r - 1)
    have := hcount_pos d r
    omega
  · intro xs hl hwt
    subst hl
    obtain ⟨h1, h2⟩ := hQ xs r hwt
    refine ⟨rank r xs, ⟨h1, h2⟩, ?_⟩
    rintro q ⟨hq, hsq⟩
    have := (hP xs.length r q hq).2.2
    rw [hsq] at this
    exact this.symm

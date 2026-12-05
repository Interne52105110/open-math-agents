import OMAStatements.S_mo_169297
import Mathlib

/-!
The tail equals the backward recursion by splitting off the first move of a word.
Killed survival is submultiplicative: if every start survives T steps with probability at most c,
then survival over T + s steps is at most c times survival over s steps.
From any start, walker 0 can walk to the site next to walker 1 in at most block steps, which
gives survival over block steps at most 1 - unitError. Geometric sums give the bounds.
-/

open OMA.S_mo_169297 in
theorem OMA.solution : type_of% @OMA.S_mo_169297.main := by
  intro n d k
  have hMpos : (0:ℝ) < (moves d k : ℝ) := by
    have : 0 < moves d k := Fintype.card_pos
    exact_mod_cast this
  have hM1 : (1:ℝ) ≤ (moves d k : ℝ) := by
    have : 0 < moves d k := Fintype.card_pos
    exact_mod_cast this
  have hadj0 : ∀ (t : ℕ) (x : Config n d k), adjacent x → survival t x = 0 := by
    intro t x hx
    cases t <;> simp [survival, hx]
  have hbd : ∀ (t : ℕ) (x : Config n d k), 0 ≤ survival t x ∧ survival t x ≤ 1 := by
    intro t
    induction t with
    | zero =>
      intro x
      simp only [survival]
      split_ifs <;> norm_num
    | succ t ih =>
      intro x
      simp only [survival]
      split_ifs
      · norm_num
      · constructor
        · exact div_nonneg (Finset.sum_nonneg fun m _ => (ih _).1) hMpos.le
        · rw [div_le_one hMpos]
          calc ∑ m, survival t (advance x m) ≤ ∑ _m : Move d k, (1:ℝ) :=
                Finset.sum_le_sum fun m _ => (ih _).2
            _ = moves d k := by simp [moves]
  -- part 1
  have h1 : ∀ (t : ℕ) (x : Config n d k), tail t x = survival t x := by
    intro t
    induction t with
    | zero => intro x; simp [tail, pathSafe, survival]
    | succ t ih =>
      intro x
      have key : ∀ y : Config n d k, ∑ w : Fin t → Move d k, pathSafe t y w
          = survival t y * (moves d k : ℝ) ^ t := by
        intro y
        rw [← ih y, tail, div_mul_cancel₀ _ (pow_ne_zero _ hMpos.ne')]
      by_cases hx : adjacent x
      · simp [tail, pathSafe, survival, hx]
      · simp only [tail, pathSafe, survival, hx, ↓reduceIte]
        rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Move d k)).sum_comp, Fintype.sum_prod_type]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        simp_rw [key]
        rw [← Finset.sum_mul, pow_succ, mul_comm ((moves d k : ℝ) ^ t) (moves d k : ℝ),
          mul_div_mul_right _ _ (pow_ne_zero _ hMpos.ne')]
  -- Markov property
  have hL : ∀ (T : ℕ) (c : ℝ), 0 ≤ c → (∀ y : Config n d k, survival T y ≤ c) →
      ∀ (s : ℕ) (x : Config n d k), survival (T + s) x ≤ c * survival s x := by
    intro T c hc hT s
    induction s with
    | zero =>
      intro x
      by_cases hx : adjacent x
      · rw [hadj0 _ _ hx, hadj0 _ _ hx, mul_zero]
      · rw [Nat.add_zero]
        simp only [survival, hx, ↓reduceIte, mul_one]
        exact hT x
    | succ s ih =>
      intro x
      by_cases hx : adjacent x
      · rw [hadj0 _ _ hx, hadj0 _ _ hx, mul_zero]
      · show survival ((T + s) + 1) x ≤ c * survival (s + 1) x
        simp only [survival, hx, ↓reduceIte]
        rw [mul_div_assoc', Finset.mul_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ih _) hMpos.le
  -- hitting
  have h01 : (0 : Fin (k+2)) ≠ 1 := by simp
  have hstep : ∀ (x : Config n d k) (h : Fin (d+1)), shift (x 1) 0 true h - x 0 h ≠ 0 →
      ∑ h', (shift ((advance x (0, h, true)) 1) 0 true h' - (advance x (0, h, true)) 0 h').val + 1
        = ∑ h', (shift (x 1) 0 true h' - x 0 h').val := by
    intro x h hne
    have e1 : advance x (0, h, true) 1 = x 1 := by
      simp [advance]
    have e0 : advance x (0, h, true) 0 = shift (x 0) h true := by simp [advance]
    rw [e1, e0]
    have hterm : ∀ h', (shift (x 1) 0 true h' - shift (x 0) h true h').val
        + (if h' = h then 1 else 0) = (shift (x 1) 0 true h' - x 0 h').val := by
      intro h'
      by_cases hh : h' = h
      · rw [hh]
        have hv : (1 : ZMod (n+2)).val = 1 := by
          rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
        have hpos : 1 ≤ (shift (x 1) 0 true h - x 0 h).val := by
          rcases Nat.eq_zero_or_pos (shift (x 1) 0 true h - x 0 h).val with h0 | h0
          · exact absurd ((ZMod.val_eq_zero _).1 h0) hne
          · exact h0
        have hs : shift (x 0) h true h = x 0 h + 1 := by simp [shift]
        rw [hs, if_pos rfl, ← sub_sub, ZMod.val_sub (by rw [hv]; exact hpos), hv]
        omega
      · simp [shift, Function.update_apply, hh]
    rw [← Finset.sum_congr rfl (fun h' _ => hterm h'), Finset.sum_add_distrib]
    simp
  have hadjD : ∀ x : Config n d k, ∑ h', (shift (x 1) 0 true h' - x 0 h').val = 0 →
      adjacent x := by
    intro x hx
    refine ⟨0, 1, h01, 0, true, ?_⟩
    funext h'
    have := (Finset.sum_eq_zero_iff.1 hx) h' (Finset.mem_univ _)
    rw [ZMod.val_eq_zero, sub_eq_zero] at this
    exact this.symm
  have hH : ∀ (D t : ℕ) (x : Config n d k), ∑ h', (shift (x 1) 0 true h' - x 0 h').val ≤ D →
      D ≤ t → survival t x ≤ 1 - (1 / (moves d k : ℝ)) ^ D := by
    intro D
    induction D with
    | zero =>
      intro t x hx _
      rw [hadj0 t x (hadjD x (Nat.le_zero.1 hx))]
      simp
    | succ D ih =>
      intro t x hx ht
      by_cases ha : adjacent x
      · rw [hadj0 t x ha]
        have : (1 / (moves d k : ℝ)) ^ (D+1) ≤ 1 :=
          pow_le_one₀ (by positivity) (by rw [div_le_one hMpos]; exact hM1)
        linarith
      · obtain ⟨h, hne⟩ : ∃ h, shift (x 1) 0 true h - x 0 h ≠ 0 := by
          by_contra hc
          apply ha
          apply hadjD
          apply Finset.sum_eq_zero
          intro h' _
          rw [ZMod.val_eq_zero]
          by_contra hh
          exact hc ⟨h', hh⟩
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hnew := ih t' (advance x (0, h, true)) (by have := hstep x h hne; omega) (by omega)
        simp only [survival, ha, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin (k+2)), h, true))]
        have hrest : ∑ m ∈ Finset.univ.erase ((0 : Fin (k+2)), h, true), survival t' (advance x m)
            ≤ (moves d k : ℝ) - 1 := by
          calc _ ≤ ∑ m ∈ Finset.univ.erase ((0 : Fin (k+2)), h, true), (1:ℝ) :=
                Finset.sum_le_sum fun m _ => (hbd t' _).2
            _ = (moves d k : ℝ) - 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                nsmul_eq_mul, mul_one, moves, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        rw [div_le_iff₀ hMpos]
        have hpw : (1 / (moves d k : ℝ)) ^ (D+1) * (moves d k : ℝ) = (1 / (moves d k : ℝ)) ^ D := by
          rw [pow_succ, mul_assoc, one_div_mul_cancel hMpos.ne', mul_one]
        rw [sub_mul, one_mul, hpw]
        linarith
  have hdistB : ∀ x : Config n d k, ∑ h', (shift (x 1) 0 true h' - x 0 h').val ≤ block n d := by
    intro x
    calc _ ≤ ∑ _h' : Fin (d+1), (n+2) := Finset.sum_le_sum fun h' _ => (ZMod.val_lt _).le
      _ = block n d := by simp [block]
  have hB : ∀ y : Config n d k, survival (block n d) y ≤ 1 - unitError n d k := by
    intro y
    rw [unitError]
    exact hH _ _ y (hdistB y) le_rfl
  have hε0 : 0 < unitError n d k := by rw [unitError]; positivity
  have hε1 : unitError n d k ≤ 1 := by
    rw [unitError]
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hMpos]; exact hM1)
  have hBpos : 0 < block n d := by unfold block; positivity
  -- iteration
  have hIt : ∀ (T : ℕ) (c : ℝ), 0 ≤ c → (∀ y : Config n d k, survival T y ≤ c) →
      ∀ (i r : ℕ) (x : Config n d k), survival (i * T + r) x ≤ c ^ i * survival r x := by
    intro T c hc hT i
    induction i with
    | zero => intro r x; simp
    | succ i ih =>
      intro r x
      rw [show (i + 1) * T + r = T + (i * T + r) by ring]
      calc _ ≤ c * survival (i * T + r) x := hL T c hc hT _ x
        _ ≤ c * (c ^ i * survival r x) := mul_le_mul_of_nonneg_left (ih r x) hc
        _ = c ^ (i + 1) * survival r x := by ring
  have hdec : ∀ (T L : ℕ) (f : ℕ → ℝ), ∑ t ∈ Finset.range (L * T), f t
      = ∑ i ∈ Finset.range L, ∑ r ∈ Finset.range T, f (i * T + r) := by
    intro T L f
    induction L with
    | zero => simp
    | succ L ih => rw [add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hG : ∀ (T : ℕ) (c : ℝ), 0 < T → 0 ≤ c → c < 1 → (∀ y : Config n d k, survival T y ≤ c) →
      ∀ (x : Config n d k) (j N : ℕ), ∑ t ∈ Finset.range N, survival t x
        ≤ ∑ t ∈ Finset.range (j * T), survival t x
          + c ^ j / (1 - c) * ∑ r ∈ Finset.range T, survival r x := by
    intro T c hT hc0 hc1 hTc x j N
    have hnn : ∀ t, 0 ≤ survival t x := fun t => (hbd t x).1
    have hP : 0 ≤ ∑ r ∈ Finset.range T, survival r x := Finset.sum_nonneg fun r _ => hnn r
    have e1 : ∑ t ∈ Finset.range N, survival t x
        ≤ ∑ t ∈ Finset.range ((N + j) * T), survival t x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        rw [Finset.mem_range] at ht ⊢
        nlinarith
      · intro t _ _; exact hnn t
    have e2 : ∑ t ∈ Finset.range ((N + j) * T), survival t x
        = ∑ t ∈ Finset.range (j * T), survival t x
          + ∑ i ∈ Finset.Ico j (N + j), ∑ r ∈ Finset.range T, survival (i * T + r) x := by
      rw [hdec T (N + j), hdec T j, Finset.sum_range_add_sum_Ico _ (by omega : j ≤ N + j)]
    have e3 : ∑ i ∈ Finset.Ico j (N + j), ∑ r ∈ Finset.range T, survival (i * T + r) x
        ≤ ∑ i ∈ Finset.Ico j (N + j), c ^ i * ∑ r ∈ Finset.range T, survival r x := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => hIt T c hc0 hTc i r x
    have e4 : ∑ i ∈ Finset.Ico j (N + j), c ^ i * ∑ r ∈ Finset.range T, survival r x
        ≤ c ^ j / (1 - c) * ∑ r ∈ Finset.range T, survival r x := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (geom_sum_Ico_le_of_lt_one hc0 hc1) hP
    linarith
  have hmean : ∀ x : Config n d k, mean x = ∑' t, survival t x := by
    intro x
    simp only [mean, h1]
  have hsum : ∀ x : Config n d k, Summable (fun t => survival t x) := fun x =>
    summable_of_sum_range_le (fun t => (hbd t x).1)
      (fun N => hG (block n d) (1 - unitError n d k) hBpos (by linarith) (by linarith) hB x 0 N)
  have hle : ∀ (x : Config n d k) (m : ℕ), partialMean m x ≤ mean x := by
    intro x m
    rw [hmean, partialMean]
    exact (hsum x).sum_le_tsum _ (fun t _ => (hbd t x).1)
  refine ⟨h1, ?_, ?_⟩
  · intro j x
    refine ⟨hle x _, ?_⟩
    rw [hmean]
    apply Real.tsum_le_of_sum_range_le (fun t => (hbd t x).1)
    intro N
    have := hG (block n d) (1 - unitError n d k) hBpos (by linarith) (by linarith) hB x j N
    have hP : ∑ r ∈ Finset.range (block n d), survival r x ≤ block n d := by
      calc _ ≤ ∑ _r ∈ Finset.range (block n d), (1:ℝ) := Finset.sum_le_sum fun r _ => (hbd r x).2
        _ = block n d := by simp
    rw [partialMean]
    have hc : 0 ≤ (1 - unitError n d k) ^ j / (1 - (1 - unitError n d k)) :=
      div_nonneg (pow_nonneg (by linarith) _) (by linarith)
    calc _ ≤ _ := this
      _ ≤ ∑ t ∈ Finset.range (j * block n d), survival t x
          + (1 - unitError n d k) ^ j / (1 - (1 - unitError n d k)) * block n d :=
            add_le_add_right (mul_le_mul_of_nonneg_left hP hc) _
      _ = _ := by rw [sub_sub_cancel]; ring
  · intro m hm q a
    have hqdef : q = Finset.univ.sup' Finset.univ_nonempty (@survival n d k m) := rfl
    have hadef : a = Finset.univ.sup' Finset.univ_nonempty (@partialMean n d k m) := rfl
    have hmB : ∀ y : Config n d k, survival m y ≤ 1 - unitError n d k := by
      intro y
      have := hL (m - block n d) 1 zero_le_one (fun y' => (hbd _ y').2) (block n d) y
      rw [Nat.sub_add_cancel hm, one_mul] at this
      exact this.trans (hB y)
    have hqm : ∀ y : Config n d k, survival m y ≤ q := by
      intro y
      rw [hqdef]
      exact Finset.le_sup' _ (Finset.mem_univ y)
    have hq0 : 0 ≤ q := le_trans (hbd m (fun _ _ => 0)).1 (hqm _)
    have hq1 : q < 1 := by
      rw [hqdef, Finset.sup'_lt_iff]
      intro y _
      have := hmB y
      linarith
    refine ⟨hq1, ?_, ?_⟩
    · rw [hadef]
      apply Finset.sup'_le
      intro x _
      exact (hle x m).trans (Finset.le_sup' (@mean n d k) (Finset.mem_univ x))
    · show Finset.univ.sup' Finset.univ_nonempty (@mean n d k) ≤ a / (1 - q)
      apply Finset.sup'_le
      intro x _
      rw [hmean]
      apply Real.tsum_le_of_sum_range_le (fun t => (hbd t x).1)
      intro N
      have := hG m q (by omega) hq0 hq1 hqm x 0 N
      have hPa : ∑ r ∈ Finset.range m, survival r x ≤ a := by
        rw [hadef]
        exact Finset.le_sup' (@partialMean n d k m) (Finset.mem_univ x)
      simp only [zero_mul, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add] at this
      calc _ ≤ _ := this
        _ ≤ 1 / (1 - q) * a := mul_le_mul_of_nonneg_left hPa (div_nonneg zero_le_one (by linarith))
        _ = a / (1 - q) := by ring

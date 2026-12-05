import OMAStatements.S_mo_192093
import Mathlib

/-!
Take `M m = 1 + e m • D m` with `e m = 1/(m+1)`, where `D m` pushes all mass towards state 1
(`!![-1,1;0,0]`) when `Nat.log 64 (m-1)` is even and towards state 0 otherwise. Then `M m → 1`.
Along row 0 of the products, `u = P 0 0` and `v = P 0 1` satisfy `u + v = 1`, and on a phase
`[64^j, 64^(j+1))` with `j` even, `u` is multiplied by `1 - 1/(t+2)` at each step, so
`u t ≤ (s+1)/(t+1)` there (`s = 64^j`), which is `≤ 1/4` for `t ≥ 8s`. Hence the Cesàro mean of
`u` at time `64 s` is `≤ 3/8`; symmetrically for odd `j` the mean of `v` is `≤ 3/8`, so the mean
of `u` is `≥ 5/8`. The `(0,0)` entry of the Cesàro means therefore has no limit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_192093.main := by
  obtain ⟨e, he_def⟩ : ∃ e : ℕ → ℝ, ∀ m, e m = 1 / ((m : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D : ℕ → Matrix (Fin 2) (Fin 2) ℝ, ∀ m, D m =
      if Even (Nat.log 64 (m - 1)) then !![-1, 1; 0, 0] else !![0, 0; 1, -1] :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Matrix (Fin 2) (Fin 2) ℝ, ∀ m i j,
      M m i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + e m * D m i j :=
    ⟨fun m => 1 + e m • D m, fun _ _ _ => rfl⟩
  have he0 : ∀ m, 0 ≤ e m := fun m => by rw [he_def]; positivity
  have he1 : ∀ m, e m ≤ 1 := fun m => by
    rw [he_def, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hD : ∀ m i j, |D m i j| ≤ 1 := by
    intro m i j
    rw [hD_def]
    split_ifs <;> fin_cases i <;> fin_cases j <;> simp
  refine ⟨M, ?_, ?_, ?_⟩
  · intro m
    constructor
    · intro i j
      have := he0 m
      have := he1 m
      rw [hM, hD_def]
      split_ifs <;> fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro i
      rw [Fin.sum_univ_two, hM, hM, hD_def]
      split_ifs <;> fin_cases i <;> simp [Matrix.one_apply]
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, hM, add_sub_cancel_left, abs_mul, abs_of_nonneg (he0 m), ← he_def]
    exact mul_le_of_le_one_right (he0 m) (hD m i j)
  · rintro ⟨L, hL⟩
    obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ, ∀ n, u n = OMA.S_mo_192093.prodUpTo M n 0 0 :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨v, hv_def⟩ : ∃ v : ℕ → ℝ, ∀ n, v n = OMA.S_mo_192093.prodUpTo M n 0 1 :=
      ⟨_, fun _ => rfl⟩
    have hstep : ∀ n, OMA.S_mo_192093.prodUpTo M (n + 1) =
        OMA.S_mo_192093.prodUpTo M n * M (n + 1) := by
      intro n
      simp [OMA.S_mo_192093.prodUpTo, List.range_succ]
    have hu : ∀ n, u (n + 1) = if Even (Nat.log 64 n) then u n * (1 - e (n + 1))
        else u n + v n * e (n + 1) := by
      intro n
      rw [hu_def, hu_def, hv_def, hstep, Matrix.mul_apply, Fin.sum_univ_two, hM, hM, hD_def,
        Nat.add_sub_cancel]
      split_ifs
      · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hv : ∀ n, v (n + 1) = if Even (Nat.log 64 n) then u n * e (n + 1) + v n
        else v n * (1 - e (n + 1)) := by
      intro n
      rw [hv_def, hu_def, hv_def, hstep, Matrix.mul_apply, Fin.sum_univ_two, hM, hM, hD_def,
        Nat.add_sub_cancel]
      split_ifs
      · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
    have hinv : ∀ n, 0 ≤ u n ∧ 0 ≤ v n ∧ u n + v n = 1 := by
      intro n
      induction n with
      | zero =>
        rw [hu_def, hv_def]
        simp [OMA.S_mo_192093.prodUpTo]
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        have h4 := he0 (n + 1)
        have h5 := he1 (n + 1)
        rw [hu n, hv n]
        split_ifs
        · exact ⟨mul_nonneg h1 (by linarith), add_nonneg (mul_nonneg h1 h4) h2,
            by linear_combination h3⟩
        · exact ⟨add_nonneg h1 (mul_nonneg h2 h4), mul_nonneg h2 (by linarith),
            by linear_combination h3⟩
    have key : ∀ (w : ℕ → ℝ) (s : ℕ), 1 ≤ s → (∀ n, 0 ≤ w n ∧ w n ≤ 1) →
        (∀ t, s ≤ t → t < 64 * s → w (t + 1) = w t * (1 - e (t + 1))) →
        (((64 * s : ℕ) : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (64 * s), w n ≤ 3 / 8 := by
      intro w s hs hw hrec
      have hdec : ∀ d, s + d ≤ 64 * s → w (s + d) ≤ ((s : ℝ) + 1) / ((s : ℝ) + d + 1) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [Nat.cast_zero, add_zero]
          rw [div_self (by positivity)]
          exact (hw s).2
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          rw [← Nat.add_assoc, hrec (s + d) (by omega) (by omega), he_def]
          push_cast
          have hX : (0 : ℝ) < (s : ℝ) + d + 1 := by positivity
          have hnn : (0 : ℝ) ≤ 1 - 1 / ((s : ℝ) + d + 1 + 1) := by
            rw [sub_nonneg, div_le_one (by positivity)]
            linarith
          have ha := mul_inv_cancel₀ hX.ne'
          have hb := mul_inv_cancel₀ (show (s : ℝ) + d + 1 + 1 ≠ 0 by positivity)
          calc w (s + d) * (1 - 1 / ((s : ℝ) + d + 1 + 1))
              ≤ ((s : ℝ) + 1) / ((s : ℝ) + d + 1) * (1 - 1 / ((s : ℝ) + d + 1 + 1)) :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = ((s : ℝ) + 1) / ((s : ℝ) + (d + 1) + 1) := by
                linear_combination (-((s : ℝ) + 1) * ((s : ℝ) + d + 1)⁻¹) * hb +
                  (((s : ℝ) + 1) * ((s : ℝ) + d + 1 + 1)⁻¹) * ha
      have hsmall : ∀ t, 8 * s < t → t ≤ 64 * s → w t ≤ 1 / 4 := by
        intro t h1 h2
        obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
        refine (hdec d h2).trans ?_
        rw [div_le_iff₀ (by positivity)]
        have h3 : (8 : ℝ) * s ≤ s + d := by exact_mod_cast h1.le
        have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
        linarith
      have hsplit : ∑ n ∈ Finset.Icc 1 (64 * s), w n =
          ∑ n ∈ Finset.Ioc 0 (8 * s), w n + ∑ n ∈ Finset.Ioc (8 * s) (64 * s), w n := by
        rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega : 8 * s ≤ 64 * s),
          ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
      have hA : ∑ n ∈ Finset.Ioc 0 (8 * s), w n ≤ 8 * s := by
        have := Finset.sum_le_card_nsmul (Finset.Ioc 0 (8 * s)) w 1 (fun n _ => (hw n).2)
        rw [Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.sub_zero] at this
        push_cast at this
        exact this
      have hB : ∑ n ∈ Finset.Ioc (8 * s) (64 * s), w n ≤ 56 * s * (1 / 4) := by
        have := Finset.sum_le_card_nsmul (Finset.Ioc (8 * s) (64 * s)) w (1 / 4)
          (fun n hn => hsmall n (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2)
        rw [Nat.card_Ioc, show 64 * s - 8 * s = 56 * s by omega, nsmul_eq_mul] at this
        push_cast at this
        exact this
      rw [hsplit, inv_mul_le_iff₀ (by positivity)]
      push_cast
      linarith
    have hc : ∀ N i j, OMA.S_mo_192093.cesaro M N i j =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, OMA.S_mo_192093.prodUpTo M n i j := by
      intro N i j
      rw [OMA.S_mo_192093.cesaro, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum : ∀ N, 1 ≤ N → OMA.S_mo_192093.cesaro M N 0 0 +
        OMA.S_mo_192093.cesaro M N 0 1 = 1 := by
      intro N hN
      rw [hc, hc, ← mul_add, ← Finset.sum_add_distrib]
      simp only [← hu_def, ← hv_def]
      rw [Finset.sum_congr rfl (fun n _ => (hinv n).2.2), Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    have hlog : ∀ j t, 64 ^ j ≤ t → t < 64 * 64 ^ j → Nat.log 64 t = j := by
      intro j t h1 h2
      exact Nat.log_eq_of_pow_le_of_lt_pow h1 (by rw [pow_succ]; omega)
    have boundA : ∀ i : ℕ, OMA.S_mo_192093.cesaro M (64 * 64 ^ (2 * i)) 0 0 ≤ 3 / 8 := by
      intro i
      rw [hc]
      simp only [← hu_def]
      refine key u _ (Nat.one_le_pow _ _ (by norm_num))
        (fun n => ⟨(hinv n).1, by linarith [(hinv n).2.1, (hinv n).2.2]⟩) ?_
      intro t h1 h2
      rw [hu t, if_pos]
      rw [hlog _ t h1 h2]
      exact even_two_mul i
    have boundB : ∀ i : ℕ, 5 / 8 ≤ OMA.S_mo_192093.cesaro M (64 * 64 ^ (2 * i + 1)) 0 0 := by
      intro i
      have h0 := Nat.one_le_pow (2 * i + 1) 64 (by norm_num)
      have h1 := hsum (64 * 64 ^ (2 * i + 1)) (by omega)
      have h2 : OMA.S_mo_192093.cesaro M (64 * 64 ^ (2 * i + 1)) 0 1 ≤ 3 / 8 := by
        rw [hc]
        simp only [← hv_def]
        refine key v _ (Nat.one_le_pow _ _ (by norm_num))
          (fun n => ⟨(hinv n).2.1, by linarith [(hinv n).1, (hinv n).2.2]⟩) ?_
        intro t h1 h2
        rw [hv t, if_neg]
        rw [hlog _ t h1 h2]
        exact Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)
      linarith
    have h00 : Filter.Tendsto (fun N => OMA.S_mo_192093.cesaro M N 0 0) Filter.atTop
        (nhds (L 0 0)) := ((continuous_id.matrix_elem 0 0).tendsto L).comp hL
    have hφA : Filter.Tendsto (fun i : ℕ => 64 * 64 ^ (2 * i)) Filter.atTop Filter.atTop := by
      refine StrictMono.tendsto_atTop (strictMono_nat_of_lt_succ fun i => ?_)
      have := Nat.pow_lt_pow_right (show 1 < 64 by norm_num) (show 2 * i < 2 * (i + 1) by omega)
      omega
    have hφB : Filter.Tendsto (fun i : ℕ => 64 * 64 ^ (2 * i + 1)) Filter.atTop
        Filter.atTop := by
      refine StrictMono.tendsto_atTop (strictMono_nat_of_lt_succ fun i => ?_)
      have := Nat.pow_lt_pow_right (show 1 < 64 by norm_num)
        (show 2 * i + 1 < 2 * (i + 1) + 1 by omega)
      omega
    have hA := le_of_tendsto' (h00.comp hφA) boundA
    have hB := ge_of_tendsto' (h00.comp hφB) boundB
    linarith

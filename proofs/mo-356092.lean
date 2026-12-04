import OMAStatements.S_mo_356092
import Mathlib

/-!
(A) If every positive-weight point had B < f i, the weighted sum would exceed B times the
total weight, so the moment ratio would exceed B. (B) Put a large negative value at b and the
constant T elsewhere, balanced so that the weighted sum vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356092.main := by
  intro ι s w hw hpos
  refine ⟨?_, ?_⟩
  · intro f B hB
    have key : ∃ i ∈ s, 0 < w i ∧ f i ≤ B := by
      by_contra hne
      have hall : ∀ i ∈ s, 0 < w i → B < f i := by
        intro i hi hwi
        by_contra h
        exact hne ⟨i, hi, hwi, not_lt.mp h⟩
      have hex : ∃ i ∈ s, 0 < w i := by
        by_contra h0
        have : ∑ i ∈ s, w i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          by_contra hne0
          exact h0 ⟨i, hi, lt_of_le_of_ne (hw i hi) (Ne.symm hne0)⟩
        linarith
      obtain ⟨k, hk, hwk⟩ := hex
      have hlt : ∑ i ∈ s, w i * B < ∑ i ∈ s, w i * f i := by
        apply Finset.sum_lt_sum
        · intro i hi
          rcases (hw i hi).lt_or_eq with h | h
          · exact (mul_lt_mul_of_pos_left (hall i hi h) h).le
          · rw [← h]; simp
        · exact ⟨k, hk, mul_lt_mul_of_pos_left (hall k hk hwk) hwk⟩
      rw [← Finset.sum_mul] at hlt
      have : B < OMA.S_mo_356092.momentRatio s w f := by
        unfold OMA.S_mo_356092.momentRatio
        rw [lt_div_iff₀ hpos]
        linarith
      linarith
    obtain ⟨i, hi, hwi, hfi⟩ := key
    refine ⟨i, hi, hwi, hfi, fun hnn => ?_⟩
    rw [abs_of_nonneg (hnn i hi)]
    exact hfi
  · rintro ⟨a, ha, b, hb, hab, hwa, hwb⟩ K hK
    classical
    obtain ⟨W, hW⟩ : ∃ W, W = ∑ i ∈ s, w i := ⟨_, rfl⟩
    have hWb : W - w b = ∑ i ∈ s.erase b, w i := by
      rw [hW, Finset.sum_erase_eq_sub hb]
    have hge : w a ≤ W - w b := by
      rw [hWb]
      exact Finset.single_le_sum (fun i hi => hw i (Finset.mem_of_mem_erase hi))
        (Finset.mem_erase.mpr ⟨hab, ha⟩)
    obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (w a + w b) / w a := ⟨_, rfl⟩
    have hTa : T * w a = (K + 1) * (w a + w b) := by
      rw [hT]
      exact div_mul_cancel₀ _ (ne_of_gt hwa)
    have hTpos : 0 < T := by
      rw [hT]
      positivity
    have hKT : K < T := by
      have h1 : K * w a < T * w a := by
        rw [hTa]
        nlinarith
      exact lt_of_mul_lt_mul_right h1 hwa.le
    obtain ⟨f, hf⟩ : ∃ f : ι → ℝ, f = fun i => if i = b then -(T * (W - w b) / w b) else T :=
      ⟨_, rfl⟩
    have hfb : f b = -(T * (W - w b) / w b) := by
      rw [hf]
      simp
    have hfo : ∀ i, i ≠ b → f i = T := by
      intro i hi
      rw [hf]
      simp [hi]
    refine ⟨f, ?_, ?_⟩
    · have hsum : ∑ i ∈ s, w i * f i = 0 := by
        rw [← Finset.add_sum_erase s _ hb]
        have h2 : ∑ i ∈ s.erase b, w i * f i = ∑ i ∈ s.erase b, w i * T :=
          Finset.sum_congr rfl (fun i hi => by rw [hfo i (Finset.ne_of_mem_erase hi)])
        rw [h2, ← Finset.sum_mul, ← hWb, hfb]
        linear_combination (-(T * (W - w b))) * (mul_inv_cancel₀ (ne_of_gt hwb))
      unfold OMA.S_mo_356092.momentRatio
      rw [hsum, zero_div]
    · intro i hi
      by_cases hib : i = b
      · have h1 : T * w a ≤ T * (W - w b) := mul_le_mul_of_nonneg_left hge hTpos.le
        have hp : 0 < T * (W - w b) / w b := by
          apply div_pos _ hwb
          nlinarith
        rw [hib, hfb, abs_neg, abs_of_pos hp, lt_div_iff₀ hwb]
        nlinarith [mul_pos hK hwa]
      · rw [hfo i hib, abs_of_pos hTpos]
        exact hKT

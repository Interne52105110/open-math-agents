import OMAStatements.S_arxiv_2109_09042
import Mathlib

/-!
Each term of the variation of `U` at a unit vector `x` is bounded by `‖S‖ * ‖T‖` times the
corresponding term of the variation of `V` at the normalised vector `T x / ‖T x‖`, since
`‖T x‖ ≤ ‖T‖`. Summing, taking `p`-th roots and suprema gives the estimate, and finiteness follows.
-/

open OMA.S_arxiv_2109_09042 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hp0 : 0 < p := by linarith
  have key : ∀ (x : {x : X // ‖x‖ ≤ 1}) (Tr : OrthogonalTree M),
      (∑ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ENNReal) ^ p) ^ p⁻¹ ≤
        ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
    intro x Tr
    obtain ⟨y0, hy0⟩ : ∃ y0, T x.val = y0 := ⟨_, rfl⟩
    by_cases h0 : y0 = 0
    · have hz : ∀ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ENNReal) ^ p = 0 := by
        intro l _
        rw [hU, hy0, h0, map_zero, map_zero, nnnorm_zero, ENNReal.coe_zero,
          ENNReal.zero_rpow_of_pos hp0]
      rw [Finset.sum_eq_zero hz, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
      exact zero_le
    · have hn : ‖y0‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hc : ((‖y0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
      obtain ⟨y, hydef⟩ : ∃ y : Y, y = ((‖y0‖ : ℝ) : ℂ)⁻¹ • y0 := ⟨_, rfl⟩
      have hy : ‖y‖ = 1 := by
        rw [hydef, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
      have hTx : ‖y0‖ ≤ ‖T‖ := by
        rw [← hy0]
        exact (T.le_opNorm x.val).trans (mul_le_of_le_one_right (norm_nonneg _) x.property)
      have hb : ∀ b : M, ‖U b x.val‖ ≤ ‖S‖ * ‖T‖ * ‖V b y‖ := by
        intro b
        have e : V b y0 = ((‖y0‖ : ℝ) : ℂ) • V b y := by
          rw [hydef, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
        rw [hU, hy0, e]
        calc ‖S (((‖y0‖ : ℝ) : ℂ) • V b y)‖ ≤ ‖S‖ * ‖((‖y0‖ : ℝ) : ℂ) • V b y‖ := S.le_opNorm _
          _ = ‖S‖ * (‖y0‖ * ‖V b y‖) := by rw [norm_smul, Complex.norm_real, norm_norm]
          _ ≤ ‖S‖ * (‖T‖ * ‖V b y‖) := by gcongr
          _ = ‖S‖ * ‖T‖ * ‖V b y‖ := by ring
      have hbn : ∀ b : M, ‖U b x.val‖₊ ≤ ‖S‖₊ * ‖T‖₊ * ‖V b y‖₊ := by
        intro b
        rw [← NNReal.coe_le_coe]
        push_cast
        exact hb b
      have hterm : ∀ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ENNReal) ^ p ≤
          (↑‖S‖₊ * ↑‖T‖₊) ^ p * (↑‖V (branch Tr l P) y‖₊ : ENNReal) ^ p := by
        intro l _
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact ENNReal.rpow_le_rpow (by exact_mod_cast hbn _) hp0.le
      calc (∑ l ∈ terminal Tr, (↑‖U (branch Tr l P) x.val‖₊ : ENNReal) ^ p) ^ p⁻¹
          ≤ ((↑‖S‖₊ * ↑‖T‖₊) ^ p *
              ∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y‖₊ : ENNReal) ^ p) ^ p⁻¹ := by
            rw [Finset.mul_sum]
            exact ENNReal.rpow_le_rpow (Finset.sum_le_sum hterm) (inv_nonneg.2 hp0.le)
        _ = (↑‖S‖₊ * ↑‖T‖₊) *
              (∑ l ∈ terminal Tr, (↑‖V (branch Tr l P) y‖₊ : ENNReal) ^ p) ^ p⁻¹ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
              mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one]
        _ ≤ (↑‖S‖₊ * ↑‖T‖₊) * variation p V P := by
            gcongr
            unfold variation
            exact le_iSup_of_le (⟨y, hy.le⟩ : {x : Y // ‖x‖ ≤ 1}) (le_iSup_of_le Tr le_rfl)
        _ = ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by ring
  have hle : variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ :=
    iSup_le fun x => iSup_le fun Tr => key x Tr
  exact ⟨lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hV P hP)) ENNReal.coe_lt_top), hle⟩

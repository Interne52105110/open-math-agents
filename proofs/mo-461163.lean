import OMAStatements.S_mo_461163
import Mathlib

/-!
For the first part take `a = b = c = 0`: the block condition reads `0 ≤ 0`, while robustness would
need `0 < 0`. For the second part take `a = -1/2`: diagonal contractions have `D 0 1 = 0`, so
`p = 1` works, but the contraction with the single entry `D 0 1 = 1` gives `2 (a + 1) p = p > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461163.main := by
  unfold OMA.S_mo_461163.robustScalar OMA.S_mo_461163.blockScalar OMA.S_mo_461163.contraction
  refine ⟨⟨0, 0, 0, ⟨1, one_pos, fun x y => ?_⟩, ?_⟩, -1 / 2, ⟨1, one_pos, ?_⟩, ?_⟩
  · norm_num
  · rintro ⟨p, _, h⟩
    have h0 := h 0 (by norm_num)
    norm_num at h0
  · intro D _ h01 _
    rw [h01]
    norm_num
  · rintro ⟨p, hp, h⟩
    have hD : ∀ x y : ℝ,
        ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x
          + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * y) ^ 2
        + ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x
          + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
      intro x y
      show ((0 : ℝ) * x + 1 * y) ^ 2 + ((0 : ℝ) * x + 0 * y) ^ 2 ≤ x ^ 2 + y ^ 2
      nlinarith [sq_nonneg x]
    have h1 : 2 * ((-1 / 2 : ℝ) + 1) * p < 0 := h _ hD
    linarith

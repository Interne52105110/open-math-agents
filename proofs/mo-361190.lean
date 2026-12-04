import OMAStatements.S_mo_361190
import Mathlib

/-!
The positive claims are matrix computations: the inverses of `g`, `h`, `s` are
`[[1, -1, 0], [0, 1, 0], [0, 0, 1]]`, `[[1, 0, -1], [0, 1, 0], [0, 0, 1]]` and `s` itself.
If `X` is upper triangular with `X g = h X`, the `(1, 2)` entries give
`X₁₁ + X₁₂ = X₁₂ + X₃₂ = X₁₂`, so `X₁₁ = 0`. Then the first column of `X` vanishes, so the
`(1, 1)` entry of `B X` is `0` for every `B`, and `X` has no left inverse.
-/

open OMA.S_mo_361190 in
theorem OMA.solution : type_of% @OMA.S_mo_361190.main := by
  refine ⟨?_, ⟨!![1, -1, 0; 0, 1, 0; 0, 0, 1], ?_, ?_⟩, ?_,
    ⟨!![1, 0, -1; 0, 1, 0; 0, 0, 1], ?_, ?_⟩, ?_, ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 0], ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · simp [g, Matrix.one_fin_three]
  · simp [g, Matrix.one_fin_three]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · simp [h, Matrix.one_fin_three]
  · simp [h, Matrix.one_fin_three]
  · intro i
    fin_cases i <;> exact ⟨rfl, rfl⟩
  · simp [s, Matrix.one_fin_three]
  · simp [s, Matrix.one_fin_three]
  · simp [s, g, h]
  · rintro ⟨X, hU, ⟨B, -, hBX⟩, hX⟩
    have g01 : g 0 1 = 1 := rfl
    have g11 : g 1 1 = 1 := rfl
    have g21 : g 2 1 = 0 := rfl
    have h00 : h 0 0 = 1 := rfl
    have h01 : h 0 1 = 0 := rfl
    have h02 : h 0 2 = 1 := rfl
    have e := congrFun (congrFun hX 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three, g01, g11,
      g21, h00, h01, h02, hU 2 1 (by decide)] at e
    have x00 : X 0 0 = 0 := by linear_combination e
    have e2 := congrFun (congrFun hBX 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_three, x00, hU 1 0 (by decide), hU 2 0 (by decide),
      Matrix.one_apply_eq] at e2
    norm_num at e2

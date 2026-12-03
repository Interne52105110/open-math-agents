import OMAStatements.S_mo_86096
import Mathlib

/-!
Put `γ = [1 2; 0 1]`, `δ = [1 1; 0 1]` and `α = [1 0; 0 2]`. Then `α γ = δ α`, so an extension
`χ'` would give `χ 1 = χ' δ = χ 2 = χ 1 * χ 1`, hence `χ 1 = 1`. An additive character with
`χ 1 = 1` is trivial, contrary to the hypothesis.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N hN χ hadd hne
  rintro ⟨χ', h1, h2⟩
  obtain ⟨x, hx⟩ := hne
  have hδ : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ∈ OMA.S_mo_86096.Gamma1 N := by
    simp [OMA.S_mo_86096.Gamma1, Matrix.det_fin_two_of]
  have hγ : (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ∈ OMA.S_mo_86096.Gamma1 N := by
    simp [OMA.S_mo_86096.Gamma1, Matrix.det_fin_two_of]
  have hα : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) ∈ OMA.S_mo_86096.Delta N := by
    simp [OMA.S_mo_86096.Delta, Matrix.det_fin_two_of]
  have hmul : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 2; 0, 1] =
      !![1, 1; 0, 1] * !![1, 0; 0, 2] := by
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    norm_num
  have e1 : χ' !![1, 1; 0, 1] = χ 1 := by
    have h3 := h1 _ hδ
    simpa using h3
  have e2 : χ' !![1, 1; 0, 1] = χ 2 := by
    have h3 := h2 _ hα _ hγ _ hδ hmul
    simpa using h3
  have h22 : χ 2 = χ 1 * χ 1 := by
    have h3 := hadd 1 1
    rwa [one_add_one_eq_two] at h3
  have hχ1 : χ 1 = 1 := by
    have h3 : χ 1 * 1 = χ 1 * χ 1 := by
      rw [mul_one]
      exact (e1.symm.trans e2).trans h22
    exact (mul_left_cancel h3).symm
  have h0 : χ 0 = 1 := by
    have h3 := hadd 0 0
    rw [add_zero] at h3
    have h4 : χ 0 * 1 = χ 0 * χ 0 := by
      rw [mul_one]
      exact h3
    exact (mul_left_cancel h4).symm
  have hnat : ∀ n : ℕ, χ (n : ZMod N) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact h0
    | succ k ih => rw [Nat.cast_succ, hadd, ih, hχ1, one_mul]
  have hNZ : NeZero N := ⟨by omega⟩
  apply hx
  rw [← ZMod.natCast_zmod_val x]
  exact hnat x.val

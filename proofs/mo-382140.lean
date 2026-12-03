import OMAStatements.S_mo_382140
import Mathlib

/-!
Counterexample with n = 2, y = (0, 4), x = (1/2, 7/2), lam = 1. The vector x minimises the
TV objective (completing the square), but the string (0, 1, 4) lies in the tube of radius 1
and is strictly shorter than the cumulative string (0, 1/2, 4) of x.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382140.main) := by
  intro h
  have H := h 2 ![0, 4] ![1/2, 7/2] 1 (by norm_num)
  have hT : ∀ z : Fin 2 → ℝ, OMA.S_mo_382140.tvObjective ![0, 4] z 1 =
      (0 - z 0) ^ 2 + (4 - z 1) ^ 2 + 1 * |z 1 - z 0| := by
    intro z
    rw [OMA.S_mo_382140.tvObjective, Fin.sum_univ_two]
    show _ + 1 * ∑ i : Fin 1, |z ⟨i.val + 1, by omega⟩ - z ⟨i.val, by omega⟩| = _
    rw [Fin.sum_univ_one]
    rfl
  have hL : ∀ z, OMA.S_mo_382140.tvObjective ![0, 4] ![1/2, 7/2] 1 ≤
      OMA.S_mo_382140.tvObjective ![0, 4] z 1 := by
    intro z
    rw [hT, hT]
    show (0 - 1/2) ^ 2 + (4 - 7/2) ^ 2 + 1 * |(7/2 : ℝ) - 1/2| ≤ _
    rw [show |(7/2 : ℝ) - 1/2| = 3 by rw [abs_of_pos (by norm_num)]; norm_num]
    nlinarith [le_abs_self (z 1 - z 0), sq_nonneg (z 0 - 1/2), sq_nonneg (z 1 - 7/2)]
  have hR := H.mp hL
  have hc : ∀ k : Fin 3, OMA.S_mo_382140.cumulative ![(0 : ℝ), 4] k = ![0, 0, 4] k := by
    intro k
    fin_cases k <;> simp [OMA.S_mo_382140.cumulative, Fin.sum_univ_two]
  have hc2 : ∀ k : Fin 3, OMA.S_mo_382140.cumulative ![(1 : ℝ)/2, 7/2] k = ![0, 1/2, 4] k := by
    intro k
    fin_cases k <;> norm_num [OMA.S_mo_382140.cumulative, Fin.sum_univ_two]
  have hs₀ : OMA.S_mo_382140.tube ![(0 : ℝ), 4] 1 ![0, 1, 4] := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [hc]
      rfl
    · intro k
      rw [hc]
      fin_cases k <;> norm_num
  have hl0 : OMA.S_mo_382140.length ![(0 : ℝ), 1, 4] =
      Real.sqrt (1 + (1 - 0) ^ 2) + Real.sqrt (1 + (4 - 1) ^ 2) := by
    rw [OMA.S_mo_382140.length, Fin.sum_univ_two]
    rfl
  have hl1 : OMA.S_mo_382140.length (OMA.S_mo_382140.cumulative ![(1 : ℝ)/2, 7/2]) =
      Real.sqrt (1 + (1/2 - 0) ^ 2) + Real.sqrt (1 + (4 - 1/2) ^ 2) := by
    rw [OMA.S_mo_382140.length, Fin.sum_univ_two]
    simp only [hc2]
    rfl
  have key := hR.2 _ hs₀
  rw [hl0, hl1] at key
  have a1 : Real.sqrt (1 + (1 - 0) ^ 2) < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a2 : Real.sqrt (1 + (4 - 1) ^ 2) < 3.17 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a3 : (1.11 : ℝ) < Real.sqrt (1 + (1/2 - 0) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a4 : (3.64 : ℝ) < Real.sqrt (1 + (4 - 1/2) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

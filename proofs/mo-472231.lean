import OMAStatements.S_mo_472231

/-!
Take `n = 1`, `p = 2`, `w₀ = (1, 1, 0, 0)` and `w₁ = (0, 0, 1, -1)`.

For a vector `v` of length `4`, `H ⊗ H` sends `v` to
`((v₀ + v₁ + v₂ + v₃) / 2, (v₀ - v₁ + v₂ - v₃) / 2, (v₀ + v₁ - v₂ - v₃) / 2, (v₀ - v₁ - v₂ + v₃) / 2)`.
Hence the transforms of `w₀`, `w₁` and `w₀ + w₁ = (1, 1, 1, -1)` are `(1, 0, 1, 0)`, `(0, 1, 0, -1)`
and `(1, 1, 1, -1)`: the sum is bent, the parts and their transforms have entries in `{-1, 0, 1}`,
and the squares of the entries of the parts add up to `4`.
-/

open OMA.S_mo_472231

namespace MO472231

theorem hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hmul_two (v : Fin 4 → ℝ) : hmul 2 v = ![(v 0 + v 1 + v 2 + v 3) / 2,
    (v 0 - v 1 + v 2 - v 3) / 2, (v 0 + v 1 - v 2 - v 3) / 2, (v 0 - v 1 - v 2 + v 3) / 2] := by
  funext s
  fin_cases s
  · simp [hmul, hpow, h, Fin.sum_univ_four]
    linear_combination (v 0 + v 1 + v 2 + v 3) * hr
  · simp [hmul, hpow, h, Fin.sum_univ_four]
    linear_combination (v 0 - v 1 + v 2 - v 3) * hr
  · simp [hmul, hpow, h, Fin.sum_univ_four]
    linear_combination (v 0 + v 1 - v 2 - v 3) * hr
  · simp [hmul, hpow, h, Fin.sum_univ_four]
    linear_combination (v 0 - v 1 - v 2 + v 3) * hr

/-- The two parts. -/
def w : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, 0, 1, -1]]

end MO472231

open MO472231 in
theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  refine ⟨1, 2, w, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    fin_cases j
    · have h0 := congrFun hj 0
      simp [w] at h0
    · have h0 := congrFun hj 2
      simp [w] at h0
  · show ∀ (j : Fin 2) (s : Fin 4), w j s = -1 ∨ w j s = 0 ∨ w j s = 1
    intro j s
    fin_cases j <;> fin_cases s <;> simp [w]
  · show ∀ (j : Fin 2) (s : Fin 4),
      hmul 2 (w j) s = -1 ∨ hmul 2 (w j) s = 0 ∨ hmul 2 (w j) s = 1
    intro j s
    rw [hmul_two]
    fin_cases j <;> fin_cases s <;> simp [w]
  · show ∑ j : Fin 2, ∑ s : Fin 4, (w j s) ^ 2 = 2 ^ (2 * 1)
    simp [Fin.sum_univ_two, Fin.sum_univ_four, w]
    norm_num
  · show ∀ s : Fin 4, (∑ j, w j) s = 1 ∨ (∑ j, w j) s = -1
    intro s
    fin_cases s <;> simp [Fin.sum_univ_two, w]
  · show ∀ s : Fin 4, hmul 2 (∑ j, w j) s = 1 ∨ hmul 2 (∑ j, w j) s = -1
    intro s
    rw [hmul_two]
    fin_cases s <;> simp [Fin.sum_univ_two, w]

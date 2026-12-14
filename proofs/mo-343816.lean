import OMAStatements.S_mo_343816
import Mathlib

/-!
The horizontal radius is a Euclidean norm, so its triangle inequality gives convexity.
The defining inequalities are closed and bound all three coordinates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  let F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => !₂[p.1, p.2.1]
  have rad (p : ℝ × ℝ × ℝ) : ‖F p‖ = Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) := by
    simp [F, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  unfold OMA.S_mo_343816.solidCone
  refine ⟨⟨(0, 0, 0), by simp⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    rw [← rad] at hx' hy'
    constructor
    · exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · rw [← rad]
      have hF : F (a • x + b • y) = a • F x + b • F y := by
        ext i
        fin_cases i <;> rfl
      rw [hF]
      change a * x.2.2 + b * y.2.2 ≤ _
      have h := norm_add_le (a • F x) (b • F y)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
      linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
  · refine (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ), (0 : ℝ))) (b := (1, 1, 1))).of_isClosed_subset
      ((isClosed_le (continuous_const (y := (0 : ℝ)))
        (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) by fun_prop)).inter
        (isClosed_le (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) by fun_prop)
          (show Continuous (fun p : ℝ × ℝ × ℝ => 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)) by
            fun_prop))) ?_
    rintro ⟨x, y, z⟩ ⟨hz, h⟩
    change 0 ≤ z at hz
    change z ≤ 1 - Real.sqrt (x ^ 2 + y ^ 2) at h
    have hs := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
    have ht := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
    have hu : x ^ 2 + y ^ 2 ≤ 1 := by nlinarith
    change (-1 ≤ x ∧ -1 ≤ y ∧ 0 ≤ z) ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1
    refine ⟨⟨?_, ?_, hz⟩, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

import OMAStatements.S_mo_387001
import Mathlib

/-!
Pointwise, swapping the first two columns negates the 3 by 3 determinant and repeating a column
gives 0 (expand with the explicit formula). Integrating, the integral of the negation is the
negation of the integral, and the integral of 0 is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  have h1 : ∀ p, (OMA.S_mo_387001.columns (Y p) (X p) (Z p)).det =
      -(OMA.S_mo_387001.columns (X p) (Y p) (Z p)).det := by
    intro p
    simp [Matrix.det_fin_three, OMA.S_mo_387001.columns]
    ring
  have h2 : ∀ p, (OMA.S_mo_387001.columns (X p) (X p) (Z p)).det = 0 := by
    intro p
    simp [Matrix.det_fin_three, OMA.S_mo_387001.columns]
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_387001.F, h1, MeasureTheory.integral_neg, neg_neg]
  · simp only [OMA.S_mo_387001.F, h2, MeasureTheory.integral_zero]

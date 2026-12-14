import OMAStatements.S_mo_335668
import Mathlib

/-!
Differentiate each component and combine the two spatial squares by the
trigonometric identity. The diagonal expression is positive off the zero vector.
-/

open OMA.S_mo_335668 in
theorem OMA.solution : type_of% @OMA.S_mo_335668.main := by
  intro L hL
  have pos (r : ℝ) : 0 < L ^ 2 + r ^ 2 := by positivity
  have key (r t a b : ℝ) :
      minkowski (fderiv ℝ (chart L) (r,t) (a,b)) =
        a ^ 2 / (1 + r ^ 2 / L ^ 2) + r ^ 2 * b ^ 2 := by
    have hr := (hasFDerivAt_id (𝕜 := ℝ) (r,t)).fst
    have ht := (hasFDerivAt_id (𝕜 := ℝ) (r,t)).snd
    have h := (((hr.pow 2).const_add (L^2)).sqrt (pos r).ne').prodMk
      ((hr.mul ht.cos).prodMk (hr.mul ht.sin))
    unfold chart
    erw [h.fderiv]
    simp [minkowski, smul_eq_mul]
    have hp := pos r
    have hs := Real.sqrt_pos.mpr hp
    field_simp
    linear_combination (L^2 + r^2) * (Real.sqrt (L^2 + r^2))^2 *
      (a^2 + r^2*b^2) * Real.sin_sq_add_cos_sq t + r^2*a^2 * Real.sq_sqrt hp.le
  refine ⟨?_,key,?_⟩
  · intro q
    refine ⟨Real.sqrt_pos.mpr (pos q.1), ?_⟩
    simp only [chart, Real.sq_sqrt (pos q.1).le]
    linear_combination -(q.1^2) * Real.sin_sq_add_cos_sq q.2
  · intro r t a b hr hn
    rw [key]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hn (by rw [ha,h])
      positivity
    · positivity

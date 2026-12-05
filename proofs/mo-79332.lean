import OMAStatements.S_mo_79332
import Mathlib

/-!
Tannery's theorem (dominated convergence for series) with bound the norm of x n: each term tends
to x n since sinc is continuous with sinc 0 = 1, and |sinc| is at most 1.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖x n‖) hx ?_ ?_
  · intro n
    have hc : Continuous (fun h : ℝ => (Real.sinc ((n : ℝ) * h) : ℂ) * x n) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).mul continuous_const
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.sinc_zero] using this
  · exact Eventually.of_forall fun h n => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)

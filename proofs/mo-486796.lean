import OMAStatements.S_mo_486796
import Mathlib

/-!
The range condition gives PA = A and taking adjoints gives its right-hand analogue. Use cyclicity and expand the remaining diagonal entries.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_486796.main := by
  intro n P A H hp hs ha _
  rw [sub_mul, one_mul, sub_eq_zero] at ha
  have hb : Aᴴ * P = Aᴴ := by
    simpa [hs] using congrArg Matrix.conjTranspose ha.symm
  have ht : trace (P * H * P - A * Aᴴ) =
      trace (P * H) - ∑ i, ∑ j, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_sub, trace_mul_comm (P * H), ← mul_assoc, hp]
    congr 1
    simp [trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hr : (trace (P * H * P - A * Aᴴ)).re =
      (trace (P * H)).re - ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [ht]
    simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
  refine ⟨ha.symm, ?_, ht, hr, ?_⟩
  · rw [← mul_assoc, ← ha, mul_assoc, hb]
  · rw [hr]
    exact sub_le_self _ (by positivity)

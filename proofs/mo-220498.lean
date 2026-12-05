import OMAStatements.S_mo_220498
import Mathlib

/-!
By the fundamental theorem of calculus the Steklov average of the continuous map `s ↦ j (u s)` has
derivative `h⁻¹ • (j (u (t+h)) - j (u t))`; the integrated equation and linearity of the integral
identify this value with the stated one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hc hu hAu hf heq t h _
  have hG : ∀ r : ℝ, HasDerivAt (fun x => ∫ s in (0:ℝ)..x, j (u s)) (j (u r)) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h1 : HasDerivAt (fun r => (∫ s in (0:ℝ)..r + h, j (u s)) - ∫ s in (0:ℝ)..r, j (u s))
      (j (u (t + h)) - j (u t)) t :=
    ((hG (t + h)).comp_add_const t h).sub (hG t)
  have hfun : (fun r => (∫ s in (0:ℝ)..r + h, j (u s)) - ∫ s in (0:ℝ)..r, j (u s)) =
      fun r => ∫ s in r..r + h, j (u s) := by
    funext r
    exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  rw [hfun] at h1
  have h2 := h1.const_smul h⁻¹
  have hAt : IntervalIntegrable (fun s => A t (u s)) MeasureTheory.volume t (t + h) :=
    ⟨(A t).integrable_comp (hu t (t + h)).1, (A t).integrable_comp (hu t (t + h)).2⟩
  have e1 : A t (h⁻¹ • ∫ s in t..t + h, u s) = h⁻¹ • ∫ s in t..t + h, A t (u s) := by
    rw [map_smul, (A t).intervalIntegral_comp_comm (hu t (t + h))]
  have e2 : (∫ s in t..t + h, (A s - A t) (u s)) =
      (∫ s in t..t + h, A s (u s)) - ∫ s in t..t + h, A t (u s) := by
    simp only [sub_apply]
    exact intervalIntegral.integral_sub (hAu t (t + h)) hAt
  have key : h⁻¹ • (j (u (t + h)) - j (u t)) = h⁻¹ • (∫ s in t..t + h, f s) -
      A t (h⁻¹ • (∫ s in t..t + h, u s)) - h⁻¹ • (∫ s in t..t + h, (A s - A t) (u s)) := by
    rw [e1, e2, heq t (t + h)]
    simp only [smul_sub]
    abel
  exact key ▸ h2

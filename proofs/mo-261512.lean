import OMAStatements.S_mo_261512
import Mathlib

/-!
Disproof with a = 1, b = 4: then g = 2 a.e. on E and g = 1/2 a.e. off E, so the integral of g
over the unit cell is 2 * (1/2) + (1/2) * (1/2) = 5/4, not 1.
-/

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  intro H
  obtain ⟨E, hE, h1, h2, g, hint, hae⟩ := H 1 4 one_pos (by norm_num)
  have hs : Real.sqrt (1 * 4) = 2 := by
    rw [show (1:ℝ) * 4 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hfin : IsFiniteMeasure OMA.S_mo_261512.cell := by
    unfold OMA.S_mo_261512.cell
    infer_instance
  have hu : OMA.S_mo_261512.cell.real univ = 1 := by
    rw [← measureReal_add_measureReal_compl hE, h1, h2]
    norm_num
  have hgh : g =ᵐ[OMA.S_mo_261512.cell]
      (E.indicator (fun _ => (3/2 : ℝ)) + fun _ => (1/2 : ℝ)) := by
    filter_upwards [hae] with x hx
    rw [hs] at hx
    by_cases hxE : x ∈ E
    · rw [if_pos hxE] at hx
      simp only [Pi.add_apply, indicator_of_mem hxE]
      linarith
    · rw [if_neg hxE] at hx
      simp only [Pi.add_apply, indicator_of_notMem hxE]
      linarith
  rw [integral_congr_ae hgh, integral_add' ((integrable_const _).indicator hE) (integrable_const _),
    integral_indicator_const _ hE, integral_const, hu, h1] at hint
  norm_num at hint

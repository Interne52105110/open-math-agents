import OMAStatements.S_mo_383375
import Mathlib

/-!
Counterexample: `f x = (1 + x ^ 2)⁻¹` is real-analytic on `ℝ`, bounded by `1`,
but `f 0 = 1 ≠ 1 / 2 = f 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  intro h
  have hA : ∀ x : ℝ, AnalyticAt ℝ (fun y : ℝ => (1 + y ^ 2)⁻¹) x := by
    intro x
    have h1 : AnalyticAt ℝ (fun y : ℝ => 1 + y ^ 2) x := by fun_prop
    exact h1.inv (by change 1 + x ^ 2 ≠ 0; positivity)
  have hB : ∀ x : ℝ, |(1 + x ^ 2)⁻¹| ≤ 1 := by
    intro x
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  obtain ⟨c, hc⟩ := h (fun x => (1 + x ^ 2)⁻¹) (fun x _ => hA x) ⟨1, hB⟩
  have h0 := hc 0
  have h1 := hc 1
  norm_num at h0 h1
  linarith

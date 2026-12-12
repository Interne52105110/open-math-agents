import OMAStatements.S_mo_368396
import Mathlib

/-!
The statement is false. Take the zero extension `E u = indicator (Ioo 0 1) u`. For a `C¹` test
function `φ`, `∫ (E 1) φ' = ∫_0^1 φ' = φ 1 - φ 0`, which is bounded by `2` when `|φ| ≤ 1`, but for
`φ = sin` it equals `sin 1 ≠ 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368396.main) := by
  intro h
  have key : ∀ φ : ℝ → ℝ, Differentiable ℝ φ → Continuous (deriv φ) →
      ∫ x, Set.indicator (Set.Ioo (0:ℝ) 1) (fun _ => (1:ℝ)) x * deriv φ x = φ 1 - φ 0 := by
    intro φ hd hc
    have e : (fun x => Set.indicator (Set.Ioo (0:ℝ) 1) (fun _ => (1:ℝ)) x * deriv φ x) =
        Set.indicator (Set.Ioo (0:ℝ) 1) (deriv φ) := by
      funext x
      by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    rw [e, MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable 0 1)
  have hE : ∀ (u : ℝ → ℝ) (x : ℝ), x ∈ Set.Ioo (0:ℝ) 1 →
      (fun u => Set.indicator (Set.Ioo (0:ℝ) 1) u) u x = u x :=
    fun u _ hx => Set.indicator_of_mem hx u
  have hM : ∃ M : ℝ, ∀ φ : ℝ → ℝ, Differentiable ℝ φ → Continuous (deriv φ) →
      (∀ x : ℝ, |φ x| ≤ 1) →
      |∫ x, Set.indicator (Set.Ioo (0:ℝ) 1) (fun _ => (1:ℝ)) x * deriv φ x| ≤ M := by
    refine ⟨2, fun φ hd hc hb => ?_⟩
    rw [key φ hd hc, abs_le]
    have h1 := abs_le.1 (hb 1)
    have h0 := abs_le.1 (hb 0)
    constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
  have hc : Continuous (deriv Real.sin) := by
    rw [Real.deriv_sin]
    exact Real.continuous_cos
  have hz := h (fun u => Set.indicator (Set.Ioo (0:ℝ) 1) u) hE hM Real.sin Real.differentiable_sin
    hc Real.abs_sin_le_one
  have h2 : Real.sin 1 - Real.sin 0 = 0 := (key Real.sin Real.differentiable_sin hc).symm.trans hz
  rw [Real.sin_zero, sub_zero] at h2
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' h2

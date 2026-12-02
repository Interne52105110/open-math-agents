import OMAStatements.S_arxiv_2101_01296
import Mathlib

/-!
With e = M / (8 pi) - 1 the bounds on M give 0 < e < 1 (using pi > 3 and sqrt pi < 2).
Then r ^ e is strictly increasing, strictly concave on (0, oo) and tends to infinity,
and multiplying by A > 0 keeps all three properties.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01296.main := by
  intro M A hA hlo hhi
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hpos := Real.pi_pos
  have h2 : (1:ℝ) ≤ (2:ℝ) ^ (1/3:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hsq : Real.pi ^ (3/2:ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : Real.sqrt Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hlo' : Real.pi ^ 2 ≤ (2:ℝ) ^ (1/3:ℝ) * Real.pi ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg Real.pi)
    linarith
  have hM1 : 8 * Real.pi < M := by nlinarith
  have hM2 : M < 16 * Real.pi := by
    have := mul_lt_mul_of_pos_left hs hpos
    rw [hsq] at hhi
    linarith
  have he0 : 0 < M / (8 * Real.pi) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    exact hM1
  have he1 : M / (8 * Real.pi) - 1 < 1 := by
    have : M / (8 * Real.pi) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y _ hxy
    show A * x ^ (M / (8 * Real.pi) - 1) < A * y ^ (M / (8 * Real.pi) - 1)
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hx) hxy he0) hA
  · have hc := (Real.strictConcaveOn_rpow he0 he1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have := hc.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, OMA.S_arxiv_2101_01296.prefactor] at this ⊢
    calc a * (A * x ^ (M / (8 * Real.pi) - 1)) + b * (A * y ^ (M / (8 * Real.pi) - 1))
        = A * (a * x ^ (M / (8 * Real.pi) - 1) + b * y ^ (M / (8 * Real.pi) - 1)) := by ring
      _ < A * (a * x + b * y) ^ (M / (8 * Real.pi) - 1) := mul_lt_mul_of_pos_left this hA
  · show Filter.Tendsto (fun r => A * r ^ (M / (8 * Real.pi) - 1)) Filter.atTop Filter.atTop
    exact Filter.Tendsto.const_mul_atTop hA (tendsto_rpow_atTop he0)

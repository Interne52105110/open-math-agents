import OMAStatements.S_mo_379955
import Mathlib

/-!
Take for `G` the Banach space of bounded real sequences, with `L n` the evaluation at `n`, and the
curve `a t n = sin (n * t)`. Each coordinate is smooth, the curve vanishes at `0`, and for every
`t` the sequence `a t` is bounded by `1`, so it comes from an element of `G`. The derivative of the
`n`-th coordinate at `0` is `n`, and no bounded sequence has `n` as its `n`-th term for all `n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379955.main := by
  refine ⟨BoundedContinuousFunction ℕ ℝ, inferInstance, inferInstance, inferInstance,
    fun n => BoundedContinuousFunction.evalCLM ℝ n, fun t n => Real.sin (n * t), ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · funext n
    simp
  · intro t
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n : ℕ => Real.sin (n * t)) 1 (fun n => ?_), fun n => rfl⟩
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
    have h1 := hv n
    have h2 : deriv (fun t : ℝ => Real.sin (n * t)) 0 = n := by
      have h3 := ((Real.hasDerivAt_sin ((n : ℝ) * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ))).deriv
      simp only [mul_zero, Real.cos_zero, mul_one, one_mul] at h3
      exact h3
    rw [h2] at h1
    have h4 : ‖v n‖ ≤ ‖v‖ := v.norm_coe_le_norm n
    have h5 : (n : ℝ) = v n := h1
    rw [← h5, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at h4
    linarith

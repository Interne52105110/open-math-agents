import OMAStatements.S_mo_257283
import Mathlib

/-!
The output norm is continuous and nonnegative. On the compact ball it attains its maximum at
some x0, so all its values there lie between 0 and its value at x0. Conversely, along the segment
t x0 with t in [0, 1], which stays in the ball, the output norm goes continuously from 0 to its
value at x0, so by the intermediate value theorem it takes every value in between.
-/

open OMA.S_mo_257283 in
theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  have hcont : Continuous (outputNorm A) := by
    show Continuous (fun x : EuclideanSpace ℂ (Fin n) => ∑ i, ‖(A.mulVec (WithLp.ofLp x)) i‖)
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const
      (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)))).norm
  have hnn : ∀ x, 0 ≤ outputNorm A x := fun x => Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hball : IsCompact {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    have h : {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} = Metric.closedBall 0 b := by
      ext x
      exact mem_closedBall_zero_iff.symm
    rw [h]
    exact isCompact_closedBall 0 b
  have h0mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    show ‖(0 : EuclideanSpace ℂ (Fin n))‖ ≤ b
    rw [norm_zero]
    exact hb
  obtain ⟨x₀, hx₀, hmax⟩ := hball.exists_isMaxOn ⟨0, h0mem⟩ hcont.continuousOn
  have hx₀' : ‖x₀‖ ≤ b := hx₀
  refine ⟨x₀, hx₀', ?_⟩
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hnn x, isMaxOn_iff.mp hmax x hx⟩
  · intro hc
    have hg : ContinuousOn (fun t : ℝ => outputNorm A ((t : ℂ) • x₀)) (Set.Icc 0 1) :=
      (hcont.comp (Complex.continuous_ofReal.smul continuous_const)).continuousOn
    have hiv := intermediate_value_Icc (zero_le_one' ℝ) hg
    have h00 : outputNorm A (((0 : ℝ) : ℂ) • x₀) = 0 := by
      rw [Complex.ofReal_zero, zero_smul]
      show ∑ i, ‖(A.mulVec (WithLp.ofLp (0 : EuclideanSpace ℂ (Fin n)))) i‖ = 0
      exact Finset.sum_eq_zero (fun i _ => by simp)
    have h11 : outputNorm A (((1 : ℝ) : ℂ) • x₀) = outputNorm A x₀ := by
      rw [Complex.ofReal_one, one_smul]
    have hc' : c ∈ Set.Icc (outputNorm A (((0 : ℝ) : ℂ) • x₀))
        (outputNorm A (((1 : ℝ) : ℂ) • x₀)) := by
      rw [h00, h11]
      exact hc
    obtain ⟨t, ht, hgt⟩ := hiv hc'
    refine ⟨(t : ℂ) • x₀, ?_, hgt⟩
    show ‖(t : ℂ) • x₀‖ ≤ b
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖x₀‖ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖x₀‖ := one_mul _
      _ ≤ b := hx₀'

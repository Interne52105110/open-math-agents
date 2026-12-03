import OMAStatements.S_mo_235774
import Mathlib

/-!
(A) f = x^2/2 and g = -x^2/2 have gradients differing by a sign, hence equal structure tensors,
but Hessian traces 1 and -1. (B) f = 0 and g = x have equal (zero) Hessians, but the structure
tensor trace of g at 0 is the Gaussian integral, which is pi, not 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  have gc0 : ∀ (c : ℝ) (i : Fin 2) (x : ℝ × ℝ),
      OMA.S_mo_235774.gradComponent (fun _ => c) i x = 0 := by
    intro c i x
    unfold OMA.S_mo_235774.gradComponent
    split <;> exact deriv_const _ _
  have gc0' : ∀ (c : ℝ) (i : Fin 2),
      OMA.S_mo_235774.gradComponent (fun _ => c) i = fun _ => 0 := by
    intro c i
    funext x
    exact gc0 c i x
  refine ⟨⟨fun p => p.1 * p.1 / 2, fun p => -(p.1 * p.1 / 2),
    (contDiff_fst.mul contDiff_fst).div_const 2,
    ((contDiff_fst.mul contDiff_fst).div_const 2).neg, ?_, ?_⟩,
    ⟨fun _ => 0, fun p => p.1, contDiff_const, contDiff_fst, ?_, ?_⟩⟩
  · intro x
    have hneg : ∀ (i : Fin 2) (y : ℝ × ℝ),
        OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => -(p.1 * p.1 / 2)) i y
          = -OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => p.1 * p.1 / 2) i y := by
      intro i y
      unfold OMA.S_mo_235774.gradComponent
      split <;> exact deriv.fun_neg
    unfold OMA.S_mo_235774.structureTensor
    funext i j
    congr 1
    funext z
    rw [hneg i, hneg j, neg_mul_neg]
  · have hf0 : OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => p.1 * p.1 / 2) 0
        = fun x => x.1 := by
      funext x
      unfold OMA.S_mo_235774.gradComponent
      rw [if_pos rfl]
      exact (((hasDerivAt_id' x.1).mul (hasDerivAt_id' x.1)).div_const 2).deriv.trans (by ring)
    have hf1 : OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => p.1 * p.1 / 2) 1
        = fun _ => 0 := by
      funext x
      unfold OMA.S_mo_235774.gradComponent
      rw [if_neg (by decide)]
      show deriv (fun _ : ℝ => x.1 * x.1 / 2) x.2 = 0
      exact deriv_const _ _
    have hg0 : OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => -(p.1 * p.1 / 2)) 0
        = fun x => -x.1 := by
      funext x
      unfold OMA.S_mo_235774.gradComponent
      rw [if_pos rfl]
      exact (((hasDerivAt_id' x.1).mul (hasDerivAt_id' x.1)).div_const 2).neg.deriv.trans
        (by ring)
    have hg1 : OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => -(p.1 * p.1 / 2)) 1
        = fun _ => 0 := by
      funext x
      unfold OMA.S_mo_235774.gradComponent
      rw [if_neg (by decide)]
      show deriv (fun _ : ℝ => -(x.1 * x.1 / 2)) x.2 = 0
      exact deriv_const _ _
    have hid : OMA.S_mo_235774.gradComponent (fun x : ℝ × ℝ => x.1) 0 0 = 1 := by
      unfold OMA.S_mo_235774.gradComponent
      rw [if_pos rfl]
      exact (hasDerivAt_id' _).deriv
    have hnid : OMA.S_mo_235774.gradComponent (fun x : ℝ × ℝ => -x.1) 0 0 = -1 := by
      unfold OMA.S_mo_235774.gradComponent
      rw [if_pos rfl]
      exact (hasDerivAt_id' _).neg.deriv
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [OMA.S_mo_235774.hessian]
    rw [hf0, hf1, hg0, hg1, hid, hnid, gc0]
    norm_num
  · intro x
    have hconst : ∀ j : Fin 2, ∃ c : ℝ,
        OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => p.1) j = fun _ => c := by
      intro j
      by_cases hj : j = 0
      · refine ⟨1, ?_⟩
        funext y
        unfold OMA.S_mo_235774.gradComponent
        rw [if_pos hj]
        exact (hasDerivAt_id' _).deriv
      · refine ⟨0, ?_⟩
        funext y
        unfold OMA.S_mo_235774.gradComponent
        rw [if_neg hj]
        exact deriv_const _ _
    unfold OMA.S_mo_235774.hessian
    funext i j
    obtain ⟨c, hc⟩ := hconst j
    rw [gc0', hc, gc0, gc0]
  · have hg0 : OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => p.1) 0 = fun _ => 1 := by
      funext y
      unfold OMA.S_mo_235774.gradComponent
      rw [if_pos rfl]
      exact (hasDerivAt_id' _).deriv
    have hg1 : OMA.S_mo_235774.gradComponent (fun p : ℝ × ℝ => p.1) 1 = fun _ => 0 := by
      funext y
      unfold OMA.S_mo_235774.gradComponent
      rw [if_neg (by decide)]
      exact deriv_const _ _
    have hsplit : (fun z : ℝ × ℝ => Real.exp (-(z.1 ^ 2 + z.2 ^ 2)))
        = fun z => Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2) := by
      funext z
      rw [← Real.exp_add]
      congr 1
      ring
    have hI : ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) ≠ 0 := by
      rw [hsplit, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (fun x : ℝ => Real.exp (-1 * x ^ 2))
        (fun y : ℝ => Real.exp (-1 * y ^ 2)), integral_gaussian]
      positivity
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    unfold OMA.S_mo_235774.structureTensor
    simp only [gc0', hg0, hg1, mul_zero, mul_one, MeasureTheory.integral_zero, add_zero]
    exact Ne.symm hI

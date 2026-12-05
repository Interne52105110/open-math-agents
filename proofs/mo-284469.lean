import OMAStatements.S_mo_284469
import Mathlib

/-!
Write `f t = ∑ n ∈ s, a n * mode n t` and take the polynomial `F z = ∑ n ∈ s, a n * z ^ n`. It is
continuous and differentiable everywhere, and on the circle
`(halfFrame t)⁻¹ * mode n t = base t ^ n`, which gives the boundary identity term by term.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284469.main := by
  rintro f - ⟨s, a, hf⟩
  refine ⟨fun z => ∑ n ∈ s, a n * z ^ n, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · exact Differentiable.differentiableOn (by fun_prop)
  · intro t
    have h : ∀ n : ℕ, (OMA.S_mo_284469.halfFrame t)⁻¹ * OMA.S_mo_284469.mode n t =
        OMA.S_mo_284469.base t ^ n := by
      intro n
      unfold OMA.S_mo_284469.halfFrame OMA.S_mo_284469.mode OMA.S_mo_284469.base
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      ring
    beta_reduce
    rw [hf t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    linear_combination (-(a n)) * h n

import OMAStatements.S_mo_303403
import Mathlib

/-!
Normalize the curvature times the squared radius, then apply
the circular and hyperbolic identities. Compare squared perimeters.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303403.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K r h
    let R := 1 / Real.sqrt K
    have hr : K * R ^ 2 = 1 := by
      rw [show R = 1 / Real.sqrt K from rfl, div_pow, one_pow, Real.sq_sqrt h.le,
        mul_one_div, div_self h.ne']
    dsimp only
    linear_combination
      4 * Real.pi ^ 2 * R ^ 2 * Real.sin_sq_add_cos_sq (r / R) +
      4 * Real.pi ^ 2 * R ^ 2 * (1 - Real.cos (r / R)) ^ 2 * hr
  · intro K r h
    let R := 1 / Real.sqrt (-K)
    have hr : -K * R ^ 2 = 1 := by
      rw [show R = 1 / Real.sqrt (-K) from rfl, div_pow, one_pow,
        Real.sq_sqrt (by linarith : 0 ≤ -K), mul_one_div, div_self (by linarith)]
    dsimp only
    linear_combination
      -4 * Real.pi ^ 2 * R ^ 2 * Real.cosh_sq_sub_sinh_sq (r / R) -
      4 * Real.pi ^ 2 * R ^ 2 * (Real.cosh (r / R) - 1) ^ 2 * hr
  · intro r
    ring
  · intro A K₁ K₂ P₁ P₂ hA hK h₁ _ e₁ e₂
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right hK (sq_pos_of_pos hA), pow_le_pow_left₀ h₁ h 2]

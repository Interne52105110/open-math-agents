import OMAStatements.S_mo_392789

/-!
Differentiate term by term: `(1 - t) log (1 - t)` has derivative `-log (1 - x) - 1` and
`t log t` has derivative `log x + 1` (both logarithms are differentiable since `0 < x < 1`).
The sum is `log x - log (1 - x)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392789.main := by
  intro x hx hx1
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
    h1.log (by linarith)
  have h3 := h1.mul h2
  have h4 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h5 := (hasDerivAt_id x).mul h4
  have hne : (1 : ℝ) - x ≠ 0 := by linarith
  have hx0 : x ≠ 0 := hx.ne'
  have h6 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t) + t * Real.log t)
      (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + (1 * Real.log x + x * x⁻¹)) x :=
    h3.add h5
  have e : -1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + (1 * Real.log x + x * x⁻¹)
      = Real.log x - Real.log (1 - x) := by
    rw [mul_div_assoc', mul_neg_one, neg_div, div_self hne, mul_inv_cancel₀ hx0]
    ring
  rw [e] at h6
  exact h6

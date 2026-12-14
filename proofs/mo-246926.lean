import OMAStatements.S_mo_246926
import Mathlib

/-!
A stabilizer of a nearby point conjugates into the stabilizer of the slice center. A ball reaching the origin would force the half-turn to fix a nonzero center.
-/

theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  constructor
  · intro G M _ _ _ _ x y S r hs hb hn g
    by_contra! h
    have hy : g⁻¹ • y ∈ S := by
      apply hb
      rw [Metric.mem_ball, ← dist_smul g, smul_inv_smul, dist_comm]
      exact h
    apply hn g
    intro k hk
    change k • y = y at hk
    have he : (g⁻¹ * k * g) • (g⁻¹ • y) = g⁻¹ • y := by
      rw [mul_smul, smul_inv_smul, mul_smul, hk]
    have hx := hs.2.2 _ _ hy (he.symm ▸ hy)
    change (g⁻¹ * k * g) • x = x at hx
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hx
    exact hx
  · rintro ⟨ε, hε, h⟩
    let x : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    obtain ⟨S, hs, hb⟩ := h x hx
    have hz : (0 : ℂ) ∈ S := by
      apply hb
      rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < ε / 2 by linarith)]
      linarith
    have he := hs.2.2 (-1 : Circle) 0 hz (by simpa [Circle.smul_def] using hz)
    change (-1 : Circle) • x = x at he
    rw [Circle.smul_def, Circle.coe_neg, Circle.coe_one, smul_eq_mul, neg_one_mul] at he
    exact hx (neg_eq_self.mp he)

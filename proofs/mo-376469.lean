import OMAStatements.S_mo_376469
import Mathlib

/-!
The action fixes the last two coordinates up to the scalar `c`, so every orbit lies in the
hyperplane `v₄ * w₃ - v₃ * w₄ = 0` (or `w₃ = 0` when `v₃ = v₄ = 0`). An open set containing `v`
would contain small perturbations of `v` leaving that hyperplane, so the orbit is not open.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376469.main := by
  intro v _
  have h1 : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      OMA.S_mo_376469.orbit v ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0} := by
    by_cases h : v.2.2.1 = 0 ∧ v.2.2.2 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      rintro w ⟨g, c, -, rfl⟩
      show 1 * (c * v.2.2.1) + 0 * (c * v.2.2.2) = 0
      rw [h.1]
      ring
    · refine ⟨v.2.2.2, -v.2.2.1, ?_, ?_⟩
      · by_contra hc
        rw [not_or, not_not, not_not, neg_eq_zero] at hc
        exact h ⟨hc.2, hc.1⟩
      · rintro w ⟨g, c, -, rfl⟩
        show v.2.2.2 * (c * v.2.2.1) + -v.2.2.1 * (c * v.2.2.2) = 0
        ring
  obtain ⟨a, b, hab, hsub⟩ := h1
  refine ⟨⟨a, b, hab, hsub⟩, ?_⟩
  intro hopen
  have hv : v ∈ OMA.S_mo_376469.orbit v := by
    refine ⟨1, 1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [OMA.S_mo_376469.act]
    · simp [OMA.S_mo_376469.act]
  have hv' : a * v.2.2.1 + b * v.2.2.2 = 0 := hsub hv
  have key : ∀ d3 d4 : ℂ, a * d3 + b * d4 ≠ 0 → False := by
    intro d3 d4 hd
    have hγ : Continuous (fun t : ℂ =>
        ((v.1, v.2.1, v.2.2.1 + t * d3, v.2.2.2 + t * d4) : ℂ × ℂ × ℂ × ℂ)) := by
      fun_prop
    have h0 : (0 : ℂ) ∈ (fun t : ℂ =>
        ((v.1, v.2.1, v.2.2.1 + t * d3, v.2.2.2 + t * d4) : ℂ × ℂ × ℂ × ℂ)) ⁻¹'
          OMA.S_mo_376469.orbit v := by
      show ((v.1, v.2.1, v.2.2.1 + 0 * d3, v.2.2.2 + 0 * d4) : ℂ × ℂ × ℂ × ℂ) ∈
        OMA.S_mo_376469.orbit v
      rw [zero_mul, zero_mul, add_zero, add_zero]
      exact hv
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hγ) 0 h0
    have ht : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    have e : a * (v.2.2.1 + ((ε / 2 : ℝ) : ℂ) * d3) +
        b * (v.2.2.2 + ((ε / 2 : ℝ) : ℂ) * d4) = 0 := hsub (hball ht)
    have htne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    have hlin : ((ε / 2 : ℝ) : ℂ) * (a * d3 + b * d4) = 0 := by
      linear_combination e - hv'
    exact hd ((mul_eq_zero.mp hlin).resolve_left htne)
  rcases hab with ha | hb
  · exact key 1 0 (by rw [mul_one, mul_zero, add_zero]; exact ha)
  · exact key 0 1 (by rw [mul_one, mul_zero, zero_add]; exact hb)

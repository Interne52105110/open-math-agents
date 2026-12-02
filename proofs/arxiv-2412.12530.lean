import OMAStatements.S_arxiv_2412_12530
import Mathlib

/-!
Write tanh as sinh / cosh, compute the derivative of the kink with the quotient rule, and
close both identities pointwise with `linear_combination`, using `cosh * cosh⁻¹ = 1` and
`cosh ^ 2 = sinh ^ 2 + 1`.
-/

open OMA.S_arxiv_2412_12530 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_12530.main := by
  intro lam _
  have hfun : kink lam = fun y => lam * (Real.sinh (lam * y) / Real.cosh (lam * y)) := by
    funext y
    rw [kink, Real.tanh_eq_sinh_div_cosh]
  have hk : ∀ x : ℝ, HasDerivAt (kink lam)
      (lam * ((Real.cosh (lam * x) * (lam * 1) * Real.cosh (lam * x)
        - Real.sinh (lam * x) * (Real.sinh (lam * x) * (lam * 1))) / Real.cosh (lam * x) ^ 2)) x := by
    intro x
    have hl : HasDerivAt (fun y : ℝ => lam * y) (lam * 1) x := (hasDerivAt_id' (x := x)).const_mul lam
    rw [hfun]
    exact (hl.sinh.div hl.cosh (Real.cosh_pos _).ne').const_mul lam
  refine ⟨?_, ?_⟩
  · funext x
    show -(-deriv (kink lam) x - kink lam x ^ 2 + lam ^ 2) = 0
    have h : Real.cosh (lam * x) * (Real.cosh (lam * x))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.cosh_pos _).ne'
    rw [(hk x).deriv, kink, Real.tanh_eq_sinh_div_cosh]
    linear_combination lam ^ 2 * (Real.cosh (lam * x) * (Real.cosh (lam * x))⁻¹ + 1) * h
  · funext x
    show -(deriv (kink lam) x - kink lam x ^ 2 + lam ^ 2) = -2 * lam ^ 2 / Real.cosh (lam * x) ^ 2
    have h : Real.cosh (lam * x) * (Real.cosh (lam * x))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.cosh_pos _).ne'
    have h2 := Real.cosh_sq (lam * x)
    rw [(hk x).deriv, kink, Real.tanh_eq_sinh_div_cosh]
    linear_combination lam ^ 2 * (Real.cosh (lam * x) * (Real.cosh (lam * x))⁻¹ + 1) * h
      - 2 * lam ^ 2 * (Real.cosh (lam * x))⁻¹ ^ 2 * h2

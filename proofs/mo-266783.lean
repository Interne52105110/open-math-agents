import OMAStatements.S_mo_266783
import Mathlib

/-!
Pick t different from 0 and 1. With p = (1, t), q = (t, 1), f = X0 + t X1, g = t X0 + X1,
in characteristic two both differences are (1 + t)(X0 + X1), whose square is
(X0^2 + X1^2)(1 + t^2), and the required vanishing and non-vanishing conditions are direct.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht1 : t ≠ 1 := fun h => ht (by simp [h])
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply ht1
    linear_combination h - h2
  have h1tt : 1 + t * t ≠ 0 := by
    intro h
    have hsq : (1 + t) ^ 2 = 0 := by linear_combination h + t * h2
    exact h1t (pow_eq_zero_iff two_ne_zero |>.mp hsq)
  refine ⟨![1, t], ![t, 1], MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1,
    MvPolynomial.C t * MvPolynomial.X 0 + MvPolynomial.X 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ht0]
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact ht1 h0.symm
  · intro h
    have h0 := congrArg (MvPolynomial.eval ![1, 0]) h
    simp at h0
    exact ht1 h0.symm
  · intro z
    simp
    linear_combination (-t * (z 0 ^ 2 + z 1 ^ 2) - z 0 * z 1 * (t - 1) ^ 2) * h2
      - z 1 ^ 2 * (1 + t ^ 2) * hinv
  · intro z
    simp
    linear_combination (-t * (z 0 ^ 2 + z 1 ^ 2) - z 0 * z 1 * (t - 1) ^ 2) * h2
      - z 0 ^ 2 * (1 + t ^ 2) * hinv
  · simp
    linear_combination t * h2
  · simp
    linear_combination t * h2
  · simpa using h1tt
  · have h1tt' : t * t + 1 ≠ 0 := by rwa [add_comm]
    simpa using h1tt'

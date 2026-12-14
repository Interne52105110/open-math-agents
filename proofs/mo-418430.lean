import OMAStatements.S_mo_418430
import Mathlib

/-!
Expand the polynomial on the circle as a finite linear combination of
orthonormal Fourier monomials. Its squared L² norm is the sum of squared
coefficient norms, and each summand is monotone on the positive ray.
-/

open OMA.S_mo_418430 AddCircle MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_418430.main := by
  intro N c
  let T := 2 * Real.pi
  have ht : 0 < T := by unfold T; positivity
  let _ : Fact (0 < T) := ⟨ht⟩
  have he (r : ℝ) :
      1 / T * (∫ x in (0 : ℝ)..T,
        ‖polyEval N c (r * Complex.exp (Complex.I * x))‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := by
    let a (n : ℕ) := c n * (r : ℂ)^n
    let P : C(AddCircle T, ℂ) := ∑ n ∈ Finset.range N, a n • fourier (n : ℤ)
    have val (x : ℝ) : P x = polyEval N c (r * Complex.exp (Complex.I * x)) := by
      simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, polyEval]
      apply Finset.sum_congr rfl
      intro n _
      rw [fourier_coe_apply, mul_pow, ← Complex.exp_nat_mul]
      unfold a
      rw [mul_assoc]
      apply congrArg (c n * ·)
      apply congrArg ((r : ℂ)^n * ·)
      apply congrArg Complex.exp
      unfold T
      push_cast
      rw [div_eq_iff (by exact_mod_cast ht.ne' : (2 : ℂ) * Real.pi ≠ 0)]
      ring
    have ho := (orthonormal_fourier (T := T)).comp (fun n : ℕ => (n : ℤ)) Nat.cast_injective
    have hs := ho.inner_sum a a (Finset.range N)
    have hi := ContinuousMap.inner_toLp (@haarAddCircle T _) P P
    have hl : ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ P =
        ∑ n ∈ Finset.range N, a n • (@fourierLp T _ 2 _ (n : ℤ)) := by
      simp only [P, map_sum, map_smul, fourierLp]
    rw [hl] at hi
    have hc : (∫ x : AddCircle T, P x * starRingEnd ℂ (P x) ∂haarAddCircle) =
        ∑ n ∈ Finset.range N, starRingEnd ℂ (a n) * a n := hi.symm.trans hs
    have hk : (∫ x : AddCircle T, ‖P x‖ ^ 2 ∂haarAddCircle) =
        ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, Complex.ofReal_sum]
      simpa only [Complex.mul_conj', Complex.conj_mul', Complex.ofReal_pow] using hc
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0
      (fun x => ‖P x‖ ^ 2), zero_add, smul_eq_mul] at hk
    have coeff (n : ℕ) : ‖a n‖ ^ 2 = ‖c n‖ ^ 2 * r ^ (2*n) := by
      rw [show a n = c n * (r : ℂ)^n from rfl, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, mul_comm n 2,
        pow_mul, sq_abs, pow_mul]
    simpa only [val, one_div, coeff] using hk
  refine ⟨he, ?_, ?_⟩
  · intro x y hx hxy
    rw [he, he]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (sq_nonneg _)
  · intro x hx h1
    rw [he]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx h1)

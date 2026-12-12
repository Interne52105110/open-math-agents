import OMAStatements.S_mo_282001
import Mathlib

/-!
Integrate the equation against the solution. The homogeneous energy forces
the derivative and endpoint values to vanish. Complete two boundary squares.
-/

open intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_282001.main := by
  intro u f a b c g k ha hb hc hu _hf eq h₀ h₁
  have cu := hu.continuous
  have du := hu.differentiable (by norm_num)
  have h : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1+1) u by norm_num; exact hu).deriv'
  have dv := h.differentiable (by norm_num)
  have hv := h.continuous
  have hw := h.continuous_deriv (by norm_num)
  have hi := integral_mul_deriv_eq_deriv_mul
    (u := deriv u) (u' := deriv (deriv u)) (v := u) (v' := deriv u)
    (a := 0) (b := 1)
    (fun x _ => (dv x).hasDerivAt) (fun x _ => (du x).hasDerivAt)
    (hw.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  simp only [← sq] at hi
  have he : (∫ x in (0 : ℝ)..1, f x * u x) =
      c * (∫ x in (0 : ℝ)..1, u x ^ 2) -
      (∫ x in (0 : ℝ)..1, deriv (deriv u) x * u x) := by
    rw [← integral_const_mul, ← integral_sub
      ((show Continuous (fun x => c * u x ^ 2) from continuous_const.mul (cu.pow 2)).intervalIntegrable _ _)
      ((show Continuous (fun x => deriv (deriv u) x * u x) from hw.mul hu.continuous).intervalIntegrable _ _)]
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    dsimp only
    rw [← eq x hx]
    ring
  have identity : (∫ x in (0 : ℝ)..1, f x * u x) =
      c * (∫ x in (0 : ℝ)..1, u x ^ 2) +
      (∫ x in (0 : ℝ)..1, deriv u x ^ 2) - deriv u 1 * u 1 + deriv u 0 * u 0 := by
    linarith
  constructor
  · rw [identity]
    subst g k
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro hf hg hk x hx
    have z : (∫ t in (0 : ℝ)..1, f t * u t) = 0 := by
      rw [integral_congr (g := fun _ => (0 : ℝ)) (by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp [hf t ht])]
      simp
    have non (v : ℝ → ℝ) : 0 ≤ ∫ t in (0 : ℝ)..1, v t ^ 2 :=
      integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    have e : a * (c * (∫ t in (0 : ℝ)..1, u t ^ 2) +
        (∫ t in (0 : ℝ)..1, deriv u t ^ 2)) + b * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
      rw [hg] at h₀
      rw [hk] at h₁
      rw [z] at identity
      linear_combination -a * identity + u 0 * h₀ + u 1 * h₁
    have hn := mul_nonneg hc (non u)
    have hu₀ : u 0 = 0 := by
      by_contra hne
      exact (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (add_nonneg hn (non _)))
        (mul_pos hb (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _))))) e
    have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t = 0 := by
      intro t ht
      by_contra hne
      have hp := integral_pos (f := fun s => deriv u s ^ 2) zero_lt_one
        (hv.pow 2).continuousOn (fun _ _ => sq_nonneg _) ⟨t,ht,sq_pos_of_ne_zero hne⟩
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha (add_pos_of_nonneg_of_pos hn hp))
        (mul_nonneg hb.le (add_nonneg (sq_nonneg _) (sq_nonneg _))))) e
    have H := integral_deriv_eq_sub (a := 0) (b := x) (fun t _ => du t)
      (hv.intervalIntegrable _ _)
    rw [integral_congr (g := fun _ => (0 : ℝ)) (by
      intro t ht
      rw [Set.uIcc_of_le hx.1] at ht
      exact hz t ⟨ht.1,ht.2.trans hx.2⟩), hu₀] at H
    simpa using H.symm
  · rw [identity]
    subst g k
    field_simp
    nlinarith [sq_nonneg (a * deriv u 0), sq_nonneg (a * deriv u 1)]
  · intro x hx
    rw [show deriv (deriv u) x = -f x + c * u x by linarith [eq x hx]]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg hc])

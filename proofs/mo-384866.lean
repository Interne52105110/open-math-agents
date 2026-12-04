import OMAStatements.S_mo_384866
import Mathlib

/-!
The statement is false. Take `a z = z`. It is holomorphic and has no zero on the punctured disc,
and the condition on the maps between Hodge pieces is empty, because the source or the target is
always the zero space. On the circle of radius `1 / 4` the path `w t = exp (π i t) / 2` is a
continuous square root of `a`, with `w 0 = 1 / 2` and `w 1 = -1 / 2`. The function on the fibre
that reads off the point separates these two values.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384866.main) := by
  intro h
  have he : ∀ t : ℝ, Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2 =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw : ∀ t : ℝ, ((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ 2 =
      OMA.S_mo_384866.loop (1 / 4) t := by
    intro t
    unfold OMA.S_mo_384866.loop
    rw [mul_pow, he t]
    push_cast
    ring
  have h0 : ((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ))) ^ 2 =
      (((1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    norm_num
  have h1 : ((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ))) ^ 2 =
      (((1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
    push_cast
    norm_num
  have hnv : ∀ z ∈ OMA.S_mo_384866.disk, ∀ w : OMA.S_mo_384866.fiber (fun z : ℂ => z) z,
      2 * w.val ≠ 0 := by
    intro z hz w hw0
    have hw1 : w.val = 0 := (mul_eq_zero.mp hw0).resolve_left two_ne_zero
    have h2 : w.val ^ 2 = z := w.2
    rw [hw1] at h2
    refine hz.1 ?_
    rw [← h2]
    norm_num
  have hT : ∀ z ∈ OMA.S_mo_384866.disk, ∀ p : ℕ,
      ∀ T : (OMA.S_mo_384866.hodge (fun z : ℂ => z) z (p : ℤ)) →ₗ[ℂ]
        (OMA.S_mo_384866.hodge (fun z : ℂ => z) z ((p : ℤ) - 1)), T = 0 := by
    intro z _ p T
    have aux : ∀ (S : Submodule ℂ (OMA.S_mo_384866.H0 (fun z : ℂ => z) z)), S = ⊥ →
        ∀ y : S, y = 0 := by
      intro S hS y
      subst hS
      exact Subtype.ext ((Submodule.mem_bot ℂ).mp y.2)
    apply LinearMap.ext
    intro x
    by_cases hp : p = 1
    · have hbot : OMA.S_mo_384866.hodge (fun z : ℂ => z) z (p : ℤ) = ⊥ := by
        unfold OMA.S_mo_384866.hodge
        exact if_neg (by omega)
      have hx0 : x = 0 := aux _ hbot x
      rw [hx0]
      simp
    · have hbot : OMA.S_mo_384866.hodge (fun z : ℂ => z) z ((p : ℤ) - 1) = ⊥ := by
        unfold OMA.S_mo_384866.hodge
        exact if_neg (by omega)
      rw [LinearMap.zero_apply]
      exact aux _ hbot (T x)
  have hcont : Continuous
      (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have key := h (fun z : ℂ => z) differentiableOn_id hnv hT (1 / 4) (by norm_num) (by norm_num)
    (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))) hcont
    (fun t _ => hw t) (fun q => q.val) h0 h1
  have key' : (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) := key
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one, mul_one,
    Complex.exp_pi_mul_I] at key'
  norm_num at key'

import OMAStatements.S_mo_503647
import Mathlib

/-!
Subtract the explicit logarithm along the circle. The difference is
constant by uniqueness of lifts, so its endpoint difference gives the
exponent. The analytic unit does not change order. Sum over the chain.
-/

open OMA.S_mo_503647 in
theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  have localOrder (s : DiscSection) (b : BoundaryLog)
      (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
      meromorphicOrderAt s.value 0 = (winding b : WithTop ℤ) := by
    let d := fun t : ℝ => b.path t -
      ((s.exponent : ℂ) * (t * periodC) + s.logUnit (circleParam t))
    have hc : Continuous circleParam := by unfold circleParam; fun_prop
    have hd : Continuous d := b.cont.sub
      ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)).add (s.cont.comp hc))
    have he (t : ℝ) : Complex.exp (d t) = 1 := by
      unfold d
      rw [Complex.exp_sub, h, div_eq_iff (Complex.exp_ne_zero _), one_mul,
        Complex.exp_add, Complex.exp_int_mul]
      rfl
    have eq := Complex.isCoveringMap_exp.const_of_comp hd
      (fun t u => Subtype.ext ((he t).trans (he u).symm)) 1 0
    have hw : b.path 1 = b.path 0 + (winding b : ℂ) * periodC :=
      Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)
    simp only [d, hw, circleParam, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, mul_zero, zero_add, Complex.exp_zero,
      show Complex.exp periodC = 1 from Complex.exp_two_pi_mul_I] at eq
    have hn : s.exponent = winding b := by
      have hp : periodC ≠ 0 := by
        unfold periodC
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hh : (s.exponent : ℂ) = (winding b : ℂ) := by
        apply mul_right_cancel₀ hp
        linear_combination -eq
      exact_mod_cast hh
    change meromorphicOrderAt ((id : ℂ → ℂ) ^ s.exponent * (Complex.exp ∘ s.logUnit)) 0 = _
    rw [mul_comm, meromorphicOrderAt_mul_of_ne_zero s.analytic.cexp (Complex.exp_ne_zero _),
      meromorphicOrderAt_zpow analyticAt_id.meromorphicAt, meromorphicOrderAt_id, mul_one, hn]
  refine ⟨localOrder, ?_⟩
  intro I F _ ν s b h
  have he : degree s = obstruction b (curveChain ν) := by
    unfold degree curveChain
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [localOrder _ _ (h i)]
    simp [obstruction]
  refine ⟨he, ?_⟩
  intro B hB hn k hk hm
  have hz := hB _ hm
  rw [map_zsmul, ← he, zsmul_eq_mul] at hz
  exact mul_ne_zero hk hn hz

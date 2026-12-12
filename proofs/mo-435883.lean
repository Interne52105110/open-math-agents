import OMAStatements.S_mo_435883
import Mathlib

/-!
Differentiate the phase by the chain rule and cancel it.
The commutation relation transports the pointwise norm identity
through the isometry, giving both operator norm bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435883.main := by
  constructor
  · intro n φ u x j hφ hu
    constructor
    · simp [Complex.norm_exp]
    · have hd := ((hφ.hasDerivAt.ofReal_comp.const_mul Complex.I).cexp.mul hu.hasDerivAt).deriv
      change deriv (fun t => Complex.exp (Complex.I * (φ (Function.update x j t) : ℂ)) *
        u (Function.update x j t)) (x j) = _ at hd
      rw [hd, hφ.hasDerivAt.ofReal_comp.deriv, Function.update_eq_self, neg_mul, Complex.exp_neg,
        inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)]
      linear_combination -(Complex.exp (Complex.I * (φ x : ℂ)) *
        Complex.ofReal (deriv (fun t => φ (Function.update x j t)) (x j)) * u x) * Complex.I_sq
  · intro H _ _ U M G h
    let T := M.comp (U.toLinearIsometry.toContinuousLinearMap.comp
      (G.comp U.symm.toLinearIsometry.toContinuousLinearMap))
    have e (v : H) : ‖T (U v)‖ = ‖(M.comp G) v‖ := by
      change ‖M (U (G (U.symm (U v))))‖ = ‖M (G v)‖
      have he : M (U (G v)) = U (M (G v)) := congrArg (fun f : H →L[ℂ] H => f (G v)) h
      rw [U.symm_apply_apply, he, U.norm_map]
    refine ⟨le_antisymm (T.opNorm_le_bound (norm_nonneg _) ?_)
      ((M.comp G).opNorm_le_bound (norm_nonneg _) ?_), e⟩
    · intro w
      obtain ⟨v, rfl⟩ := U.surjective w
      rw [e, U.norm_map]
      exact (M.comp G).le_opNorm v
    · intro v
      rw [← e]
      simpa only [U.norm_map] using T.le_opNorm (U v)

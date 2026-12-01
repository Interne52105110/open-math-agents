import OMAStatements.S_mo_254235

/-!
Take `X t = !![sin t, cos t; cos t, -sin t]` and `Y t = !![cos t, -sin t; -sin t, -cos t]`,
with period `2 π`.

`X t` is a reflection: `X t * X t = 1`, so `X t ^ 3 = X t` and the system reduces to `X' = Y`,
`Y' = -X`, which holds entry by entry. The off-diagonal entries of `X t` and `Y t` are `cos t`
and `-sin t`; they never vanish together, so `X t` and `Y t` are never both diagonal.
-/

namespace MO254235

/-- The solution `X`. -/
noncomputable def X (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sin t, Real.cos t; Real.cos t, -Real.sin t]

/-- The solution `Y`. -/
noncomputable def Y (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; -Real.sin t, -Real.cos t]

theorem X_sq (t : ℝ) : X t * X t = 1 := by
  have h := Real.sin_sq_add_cos_sq t
  rw [X, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1
  refine congrArg₂ _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)) (congrArg₂ _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)) rfl)
  · linear_combination h
  · ring
  · ring
  · linear_combination h

theorem X_cube (t : ℝ) : X t ^ 3 = X t := by
  rw [pow_succ, pow_two, X_sq, one_mul]

theorem rhs (t : ℝ) : Y t - (X t ^ 3 - X t) = Y t := by
  rw [X_cube, sub_self, sub_zero]

end MO254235

open MO254235 in
theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  refine ⟨X, Y, 2 * Real.pi, Real.two_pi_pos, ?_, ?_, ⟨0, Real.pi, ?_⟩, ?_, ?_⟩
  · intro t
    show X (t + 2 * Real.pi) = X t
    rw [X, X, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro t
    show Y (t + 2 * Real.pi) = Y t
    rw [Y, Y, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro h
    have h1 : X 0 0 1 = X Real.pi 0 1 := congrFun (congrFun (congrArg Prod.fst h) 0) 1
    have h2 : X 0 0 1 = Real.cos 0 := rfl
    have h3 : X Real.pi 0 1 = Real.cos Real.pi := rfl
    rw [h2, h3, Real.cos_zero, Real.cos_pi] at h1
    norm_num at h1
  · intro t i j
    rw [rhs]
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    fin_cases i <;> fin_cases j
    · exact ⟨hs, hc⟩
    · exact ⟨hc, hs.neg⟩
    · exact ⟨hc, hs.neg⟩
    · exact ⟨hs.neg, hc.neg⟩
  · rintro t ⟨hX, hY⟩
    have h1 : Real.cos t = 0 := hX (by decide : (0 : Fin 2) ≠ 1)
    have h2 : -Real.sin t = 0 := hY (by decide : (0 : Fin 2) ≠ 1)
    have h := Real.sin_sq_add_cos_sq t
    rw [h1, neg_eq_zero.mp h2] at h
    norm_num at h

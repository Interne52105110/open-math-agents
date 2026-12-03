import OMAStatements.S_mo_378716
import Mathlib

/-!
From `hK` and `d η = 0` we get `d (Λ η) = I • DStar η`. Then
`⟪Λ η, Λ η⟫ = ⟪η, L (Λ η)⟫ = (I / 2π) * I * ⟪DStar η, DStar η⟫`, so
`2π ‖Λ η‖² = -‖DStar η‖²`, forcing `Λ η = 0` and then `DStar η = 0`.
The adjoint of `hK` gives `dStar (L x) - L (dStar x) = I • D x`, which yields the last claim.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_378716.main := by
  intro E _ _ L Λ d dStar D DStar η hL hd hD hcomm hK h1 h2 h3
  have hL' : ∀ x z, ⟪x, Λ z⟫_ℂ = ⟪L x, z⟫_ℂ := fun x z => by
    rw [← inner_conj_symm, ← hL, inner_conj_symm]
  have hD' : ∀ x z, ⟪x, DStar z⟫_ℂ = ⟪D x, z⟫_ℂ := fun x z => by
    rw [← inner_conj_symm, ← hD, inner_conj_symm]
  have hA : d (Λ η) = Complex.I • DStar η := by
    have := hK η
    rw [h1, map_zero, zero_sub, neg_smul, neg_inj] at this
    exact this
  have e1 : ⟪Λ η, Λ η⟫_ℂ
      = (Complex.I / (2 * (Real.pi : ℂ))) * Complex.I * ⟪DStar η, DStar η⟫_ℂ := by
    rw [← hL η (Λ η), h3, inner_smul_right, inner_add_right, hd η, hD η, h2,
      inner_zero_left, add_zero, hA, inner_smul_right]
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have e2 : (2 * (Real.pi : ℂ)) * ((‖Λ η‖ : ℂ)) ^ 2 = -((‖DStar η‖ : ℂ)) ^ 2 := by
    linear_combination (2 * (Real.pi : ℂ)) * e1
      + (((‖DStar η‖ : ℂ)) ^ 2 * (2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ))⁻¹)) * Complex.I_sq
      + (-((‖DStar η‖ : ℂ)) ^ 2) * mul_inv_cancel₀ hpi
  have e3 : 2 * Real.pi * ‖Λ η‖ ^ 2 = -‖DStar η‖ ^ 2 := by exact_mod_cast e2
  have e4 : ‖Λ η‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖Λ η‖, sq_nonneg ‖DStar η‖, Real.pi_pos]
  have hΛ : Λ η = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e4)
  have hDS : DStar η = 0 := by
    have := hA
    rw [hΛ, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left Complex.I_ne_zero
  have hadj : ∀ x, dStar (L x) - L (dStar x) = Complex.I • D x := by
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [inner_sub_left, ← hd (L x) y, ← hL' x (d y), ← hL' (dStar x) y, ← hd x (Λ y),
      ← inner_sub_right, hK, inner_smul_right, hD' x y, inner_smul_left, Complex.conj_I]
  refine ⟨hΛ, hDS, ?_⟩
  have e := hadj η
  rw [h2, map_zero, sub_zero] at e
  simp only [e, hcomm, h1, map_zero, add_zero, zero_add, map_smul]

import OMAStatements.S_mo_412430
import Mathlib

/-!
Take for `π` the restriction of `κ` to `A`, i.e. `κ` composed with the inclusion `A → A⁺`.
With `a = 0` and `z = 1` the hypothesis gives `V† V = 1`, so `V` is an isometry.
With `z = 0` it gives `V† κ(a) V = φ a`, the compression identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412430.main := by
  intro A H K _ _ _ _ _ _ _ φ κ V hV
  refine ⟨κ.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A), ?_, ?_⟩
  · rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    have h := hV 0 1
    have e : (1 : K →L[ℂ] K) ∘L V = V := ContinuousLinearMap.id_comp V
    rw [Unitization.inr_zero, add_zero, map_zero, zero_add, one_smul, Unitization.inl_one,
      map_one, e] at h
    exact h
  · intro a
    have h := hV a 0
    rw [Unitization.inl_zero, zero_add, zero_smul, add_zero] at h
    exact h

import OMAStatements.S_mo_206747
import Mathlib

/-!
Project along the unit vector to construct the linear inverse. Apply uniqueness in the pushout to identify the other inverse.
-/

open OMA.S_mo_206747 in
theorem OMA.solution : type_of% @OMA.S_mo_206747.main := by
  constructor
  · intro N ν h H
    have hh : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
    let E := EuclideanSpace ℝ (Fin (N+1))
    have mem (x : EuclideanSpace ℝ (Fin (N+1))) : x - inner ℝ x ν • ν ∈ H := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [inner_sub_left, real_inner_smul_left, hh, mul_one, sub_self]
    let e : (H × ℝ) ≃ₗ[ℝ] E :=
      { toFun := fun p => p.1.val + p.2 • ν
        invFun := fun x => (⟨_, mem x⟩, inner ℝ x ν)
        left_inv := by
          rintro ⟨v,t⟩
          have hv : inner ℝ v.val ν = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
          apply Prod.ext
          · apply Subtype.ext
            simp [inner_add_left, real_inner_smul_left, hv, h]
          · simp [inner_add_left, real_inner_smul_left, hv, h]
        right_inv := fun x => sub_add_cancel _ _
        map_add' := by
          intro x y
          simp [add_smul, add_add_add_comm]
        map_smul' := by
          intro r x
          simp [smul_add, smul_smul] }
    exact ⟨e, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro B G P _ _ _ e i j h hu
    have hij : i = j := by
      ext x
      obtain ⟨b, rfl⟩ := e.surjective x
      exact DFunLike.congr_fun h b
    subst j
    obtain ⟨f, hf, _⟩ := hu G (MonoidHom.id G) (MonoidHom.id G) rfl
    have l (x : G) : f (i x) = x := DFunLike.congr_fun hf.1 x
    have eq : i.comp f = MonoidHom.id P := by
      apply (hu P i i rfl).unique
      · have t : (i.comp f).comp i = i := MonoidHom.ext fun x => congrArg i (l x)
        exact ⟨t,t⟩
      · exact ⟨rfl,rfl⟩
    let t : P ≃* G :=
      { toFun := f
        invFun := i
        left_inv := fun x => DFunLike.congr_fun eq x
        right_inv := l
        map_mul' := map_mul f }
    exact ⟨rfl, t, rfl⟩

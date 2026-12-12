import OMAStatements.S_mo_49335
import Mathlib

/-!
Extend the action maps by continuity. All identities extend from the dense original space, including the inverse and group laws.
-/

open UniformSpace in
theorem OMA.solution : type_of% @OMA.S_mo_49335.main := by
  intro G V _ _ _ ρ
  let T (g : G) := Completion.map (ρ g)
  have ct (g : G) : Continuous (T g) := Completion.continuous_map
  have co (g : G) (x : V) : T g x = ↑(ρ g x) :=
    Completion.map_coe (ρ g).isometry.uniformContinuous x
  have one (x : Completion V) : T 1 x = x := by
    refine Completion.induction_on x (isClosed_eq (ct 1) continuous_id) ?_
    intro v
    simp [co]
  have mul (g h : G) (x : Completion V) : T (g * h) x = T g (T h x) := by
    refine Completion.induction_on x (isClosed_eq (ct _) ((ct g).comp (ct h))) ?_
    intro v
    simp [co]
  let e (g : G) : Completion V ≃ₗᵢ[ℝ] Completion V :=
    { toFun := T g
      invFun := T g⁻¹
      left_inv := fun x => by rw [← mul, inv_mul_cancel, one]
      right_inv := fun x => by rw [← mul, mul_inv_cancel, one]
      map_add' := by
        intro x y
        refine Completion.induction_on₂ x y (isClosed_eq ((ct g).comp
          (continuous_fst.add continuous_snd)) (((ct g).comp continuous_fst).add
            ((ct g).comp continuous_snd))) ?_
        intro a b
        rw [← Completion.coe_add, co, map_add, Completion.coe_add, co, co]
      map_smul' := by
        intro r x
        change T g (r • x) = r • T g x
        refine Completion.induction_on x (isClosed_eq ((ct g).comp
          (continuous_id.const_smul r)) ((ct g).const_smul r)) ?_
        intro a
        rw [← Completion.coe_smul, co, map_smul, Completion.coe_smul, co]
      norm_map' := by
        intro x
        refine Completion.induction_on x (isClosed_eq (ct g).norm continuous_norm) ?_
        intro a
        change ‖T g (a : Completion V)‖ = ‖(a : Completion V)‖
        rw [co, Completion.norm_coe, Completion.norm_coe, (ρ g).norm_map] }
  let E : G →* (Completion V ≃ₗᵢ[ℝ] Completion V) :=
    { toFun := e
      map_one' := LinearIsometryEquiv.ext one
      map_mul' := fun g h => LinearIsometryEquiv.ext (mul g h) }
  refine ⟨E, co, ?_⟩
  intro F h
  apply MonoidHom.ext
  intro g
  apply LinearIsometryEquiv.ext
  intro x
  exact Completion.induction_on x (isClosed_eq (F g).continuous (E g).continuous)
    (fun a => (h g a).trans (co g a).symm)

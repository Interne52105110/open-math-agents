import OMAStatements.S_mo_306813
import Mathlib

/-!
Conjugate by the unitary and undo this by conjugating by its adjoint.
The fixed point equation for every input is precisely centrality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  let Ad (u : unitary A) : A ≃⋆ₐ[R] A :=
    { toFun := fun x => (u : A) * x * star (u : A)
      invFun := fun x => star (u : A) * x * (u : A)
      left_inv := by
        intro x
        dsimp only
        rw [← mul_assoc, ← mul_assoc, u.property.1, one_mul,
          mul_assoc, u.property.1, mul_one]
      right_inv := by
        intro x
        dsimp only
        rw [← mul_assoc, ← mul_assoc, u.property.2, one_mul,
          mul_assoc, u.property.2, mul_one]
      map_add' := by intro x y; rw [mul_add, add_mul]
      map_mul' := by
        intro x y
        simp only [mul_assoc]
        rw [← mul_assoc (star (u : A)) (u : A), u.property.1, one_mul]
      map_star' := by intro x; simp only [star_mul, star_star, mul_assoc]
      map_smul' := by intro r x; rw [mul_smul_comm, smul_mul_assoc] }
  refine ⟨Ad, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply StarAlgEquiv.ext
    intro x
    change (1 : A) * x * star (1 : A) = x
    rw [one_mul, star_one, mul_one]
  · intro u v x
    change ((u : A) * v) * x * star ((u : A) * v) =
      (u : A) * ((v : A) * x * star (v : A)) * star (u : A)
    simp only [star_mul, mul_assoc]
  · intro u
    apply StarAlgEquiv.ext
    intro x
    change star (u : A) * x * (u : A) = star (u : A) * x * star (star (u : A))
    rw [star_star]
  · intro u
    rw [Subalgebra.mem_center_iff]
    constructor
    · intro h x
      exact ((commute_unitary_iff_star_right_conjugate u.property).mpr
        (DFunLike.congr_fun h x)).symm.eq
    · intro h
      exact StarAlgEquiv.ext fun x =>
        (commute_unitary_iff_star_right_conjugate u.property).mp (h x).symm

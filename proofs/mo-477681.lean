import OMAStatements.S_mo_477681
import Mathlib

/-!
Take the kernel of the norm of the determinant, viewed as a monoid homomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  intro F _ n
  let d : Matrix.GeneralLinearGroup (Fin n) F →* ℝ :=
    { toFun := fun g => ‖g.val.det‖
      map_one' := by simp
      map_mul' := by
        intro g h
        change ‖(g.val * h.val).det‖ = ‖g.val.det‖ * ‖h.val.det‖
        rw [Matrix.det_mul, norm_mul] }
  exact ⟨d.ker, inferInstance, fun _ => Iff.rfl⟩

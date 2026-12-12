import OMAStatements.S_mo_107260
import Mathlib

/-!
Mathlib's `Matrix.GeneralLinearGroup.center_eq_range_scalar` says that the center is the range
of the scalar embedding `Fˣ →* GL n F`, which is injective for n ≥ 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_107260.main := by
  intro F _ n hn
  have hc := Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin n) (R := F)
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) (R := F)) := by
    intro u v huv
    have := congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) F =>
      A.1 ⟨0, by omega⟩ ⟨0, by omega⟩) huv
    simp [Matrix.GeneralLinearGroup.coe_scalar] at this
    exact Units.ext this
  refine ⟨fun A => ?_, ⟨(MulEquiv.subgroupCongr hc).trans (MonoidHom.ofInjective hinj).symm⟩⟩
  rw [hc, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal]⟩
  · rintro ⟨c, h⟩
    exact ⟨c, Units.ext (by rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h,
      Matrix.smul_one_eq_diagonal])⟩

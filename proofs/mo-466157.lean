import OMAStatements.S_mo_466157
import Mathlib

/-!
The principal congruence subgroup is the kernel of reduction modulo the ideal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  constructor
  · intro R _ n A
    exact Matrix.isUnit_iff_isUnit_det A
  · intro R _ I n
    let f := Matrix.GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)
    refine ⟨f.ker, inferInstance, ?_⟩
    intro X
    rw [MonoidHom.mem_ker, ← map_one f]
    constructor
    · intro h i j
      exact Ideal.Quotient.eq.mp (congrArg (fun Y => (Y : Matrix.GeneralLinearGroup
        (Fin n) (R ⧸ I)).val i j) h)
    · intro h
      exact Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.mpr (h i j))

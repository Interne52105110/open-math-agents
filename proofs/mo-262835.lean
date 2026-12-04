import OMAStatements.S_mo_262835
import Mathlib

/-!
Characters `C →* Bˣ` correspond to monoid maps `C →* B` (since `C` is a group, via
`MonoidHom.toHomUnitsMulEquiv`), which correspond to algebra maps out of the monoid algebra
by `MonoidAlgebra.lift`. Naturality is checked on the basis elements `single c 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262835.main := by
  intro R C _ _ _
  refine ⟨fun B _ _ => (MonoidHom.toHomUnitsMulEquiv (G := C) (M := B)).toEquiv.symm.trans
    (MonoidAlgebra.lift R B C), ?_⟩
  intro B D _ _ _ _ f χ
  apply (MonoidAlgebra.lift R D C).symm.injective
  ext c
  simp

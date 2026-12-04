import OMAStatements.S_mo_463244
import Mathlib

/-!
Apply the foundation property of `A` to the empty element `e`: its hypothesis holds vacuously, and its
conclusion gives an element of `e`, a contradiction. So no `A` has the property at all.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463244.main := by
  rintro D mem ⟨e, he⟩ φ ⟨A, hA, -⟩
  obtain ⟨y, -, hy⟩ := hA e (fun y hy => absurd hy (he y))
  exact he y hy

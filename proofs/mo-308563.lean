import OMAStatements.S_mo_308563
import Mathlib

/-!
Counterexample: C is the preorder category on Fin 2, P is the discrete category on (c ⟶ 0),
H is the second projection, and the arrow (op 0, 0) ⟶ (op 0, 1) would give a functor from a
nonempty category to the empty discrete category on (1 ⟶ 0).
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308563.main) := by
  intro h
  obtain ⟨F⟩ := h (Fin 2) (yoneda.obj (0 : Fin 2) ⋙ typeToCat)
    (CategoryTheory.Prod.snd _ _) (Opposite.op 0, 0) (Opposite.op 0, 1)
    (Prod.mkHom (𝟙 (Opposite.op (0 : Fin 2))) (homOfLE (by decide)))
  have x : ((1 : Fin 2) ⟶ 0) := (F.obj (Discrete.mk (𝟙 (0 : Fin 2)))).as
  exact absurd (leOfHom x) (by decide)

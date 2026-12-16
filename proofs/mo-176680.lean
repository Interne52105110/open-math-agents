import OMAStatements.S_mo_176680
import Mathlib

/-!
A colouring separating different vertices gives an embedding.
Count these embeddings by the falling factorial formula.
-/

open OMA.S_mo_176680 in
theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro n x
  rw [← Fintype.card_coe]
  let e : ↥(properCliqueColourings n x) ≃ (Fin n ↪ Fin x) :=
    { toFun := fun f => ⟨f.val, fun {i j} h =>
        Classical.byContradiction fun hn => (Finset.mem_filter.mp f.property).2 i j hn h⟩
      invFun := fun f => ⟨f, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun _ _ h => f.injective.ne h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

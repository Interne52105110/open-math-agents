import OMAStatements.S_mo_177252
import Mathlib

/-!
Since `v.left ≫ u.left = 𝟙`, contravariance gives `H.map u.left.op ≫ H.map v.left.op = 𝟙`, so
`H.map v.left.op` is a left inverse of `H.map u.left.op`. An element `z = H.map u.left.op y` of
`F X p` is sent by `H.map v.left.op` to `y`, which therefore lies in `F Y p`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_177252.main := by
  intro H F hF X Y u v hvu p
  have h1 : H.map u.left.op ≫ H.map v.left.op = CategoryTheory.CategoryStruct.id _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp, hvu, CategoryTheory.op_id,
      CategoryTheory.Functor.map_id]
  have key : ∀ y, (H.map v.left.op).hom ((H.map u.left.op).hom y) = y := fun y =>
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h1) y
  ext z
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, hF u p y hy⟩
  · rintro ⟨⟨y, rfl⟩, hz⟩
    refine ⟨y, ?_, rfl⟩
    rw [← key y]
    exact hF v p _ hz

import OMAStatements.S_mo_498332
import Mathlib

/-!
The first part is Mathlib's characterisation of left adjoints through terminal objects of the
costructured arrow categories. For the second, two right adjoints of `L` are naturally isomorphic
(`Adjunction.rightAdjointUniq`), so `R.obj Y ≅ S.obj Y`, and isomorphic objects of a skeletal
category are equal.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC _ L
  exact ⟨isLeftAdjoint_iff_hasTerminal_costructuredArrow,
    fun R S h1 h2 Y => hC ⟨(Adjunction.rightAdjointUniq h1 h2).app Y⟩⟩

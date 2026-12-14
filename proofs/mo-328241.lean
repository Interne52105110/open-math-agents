import OMAStatements.S_mo_328241
import Mathlib

/-!
Use Mathlib's generation theorem for multiplicative properties of simplex maps.
The two given formulas agree pointwise with the standard generators.
-/

open OMA.S_mo_328241 in
open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_328241.main := by
  intro m n f
  let W : MorphismProperty SimplexCategory := fun _ _ g => Generated g.toOrderHom
  let _ : W.IsMultiplicative := {
    id_mem := fun X => Generated.id X.len
    comp_mem := fun _ _ hf hg => Generated.comp hg hf }
  have hw : W = ⊤ := by
    apply SimplexCategory.morphismProperty_eq_top
    · intro k i
      change Generated (Fin.succAboveOrderEmb i).toOrderHom
      have e : (Fin.succAboveOrderEmb i).toOrderHom = coface k i := by
        apply OrderHom.ext
        funext x
        change (i.succAbove x) = (if h : x.val < i.val then
          (⟨x.val, by omega⟩ : Fin (k + 2)) else ⟨x.val + 1, by omega⟩)
        unfold Fin.succAbove
        by_cases h : x.val < i.val
        · simp only [if_pos (show x.castSucc < i from h), dif_pos h]
          rfl
        · simp only [if_neg (show ¬ x.castSucc < i from h), dif_neg h]
          rfl
      rw [e]
      exact Generated.coface k i
    · intro k j
      change Generated j.predAboveOrderHom
      have e : j.predAboveOrderHom = codegen k j := by
        apply OrderHom.ext
        funext x
        change (j.predAbove x) = (if h : x.val ≤ j.val then
          (⟨x.val, by omega⟩ : Fin (k + 1)) else ⟨x.val - 1, by omega⟩)
        unfold Fin.predAbove
        by_cases h : x.val ≤ j.val
        · simp only [dif_neg (show ¬ j.castSucc < x from Nat.not_lt.mpr h), dif_pos h]
          rfl
        · simp only [dif_pos (show j.castSucc < x from Nat.lt_of_not_ge h), dif_neg h]
          rfl
      rw [e]
      exact Generated.codegen k j
  change W (SimplexCategory.mkHom f)
  rw [hw]
  trivial

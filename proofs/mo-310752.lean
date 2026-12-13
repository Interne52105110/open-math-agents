import OMAStatements.S_mo_310752
import Mathlib

/-!
The forgetful functor creates colimits preserved by the monad. This supplies both conclusions.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_310752.main := by
  intro C _ J _ _ T _
  have h := hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (J := J) (Monad.forget T)
  exact ⟨h, inferInstance⟩

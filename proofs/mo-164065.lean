import OMAStatements.S_mo_164065
import Mathlib

/-!
Each ideal becomes finitely generated on every member of the cover. Descend finite generation along the cover.
-/

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  intro A _ s hs h
  refine ⟨fun I => Ideal.fg_of_localizationSpan (s : Set A) hs ?_⟩
  intro g
  have := h g.val g.property
  exact IsNoetherian.noetherian _

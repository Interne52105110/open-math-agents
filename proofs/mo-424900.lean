import OMAStatements.S_mo_424900
import Mathlib

/-!
Exchange the two membership arguments. Apply the two inclusions to obtain the triple complement identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  intro α β r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    exact ⟨fun h _ ha _ hb => h hb _ ha, fun h _ hb _ ha => h ha _ hb⟩
  · exact fun _ _ ha _ hb => hb _ ha
  · exact fun _ _ hb _ ha => ha _ hb
  · exact fun _ _ h _ hb _ ha => hb _ (h ha)
  · intro A
    exact Set.Subset.antisymm (fun _ hb _ ha => hb _ (fun _ hc => hc _ ha))
      (fun _ hb _ ha => ha _ hb)

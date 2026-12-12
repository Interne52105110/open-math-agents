import OMAStatements.S_mo_262884
import Mathlib

/-!
Exchange the two quantifiers. Each class lies in its double orthogonal,
so a third application gives the original orthogonal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262884.main := by
  intro C _ S T
  refine ⟨⟨fun h g hg f hf => h hf g hg, fun h f hf g hg => h hg f hf⟩, ?_, ?_⟩
  · exact Set.Subset.antisymm (fun _ h g hg => h g (fun f hf => hf g hg))
      (fun f hf _ hg => hg f hf)
  · exact Set.Subset.antisymm (fun _ h f hf => h f (fun g hg => hg f hf))
      (fun g hg _ hf => hf g hg)

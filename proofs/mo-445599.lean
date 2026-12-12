import OMAStatements.S_mo_445599
import Mathlib

/-!
Compare the two types by classical choice. Either all reals form a thin
set, or the embedding into the quotient forces a strict self-bound.
-/

open OMA.S_mo_445599 in
theorem OMA.solution : type_of% @OMA.S_mo_445599.main := by
  intro _ W R Q d
  exfalso
  rcases Function.Embedding.total R W with h | h <;> obtain ⟨f⟩ := h
  · exact d.reals.proper (d.reals.thin f _ (fun _ _ _ _ h => f.injective h))
  · obtain ⟨g, hg⟩ := d.rq
    obtain ⟨b, hb⟩ := d.bounded (fun w => g (f w)) (fun _ => True)
      (fun _ _ _ _ h => f.injective (hg h))
    exact d.irr b (hb b trivial)

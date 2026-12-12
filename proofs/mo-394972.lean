import OMAStatements.S_mo_394972
import Mathlib

/-!
Compose the witnessing functions. The cardinality of each image is
bounded by its source, giving the inequality by the infimum property.
-/

open OMA.S_mo_394972 in
theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨fun A => ⟨id, fun X h => by rw [Set.image_id]; exact h⟩, ?_, ?_⟩
  · rintro A B C ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨fun x => g (f x), fun X h => by simpa only [Set.image_image] using hg _ (hf X h)⟩
  · rintro A B ⟨f, hf⟩ hA
    unfold minCard
    apply le_csInf (hA.image _)
    rintro _ ⟨X, hx, rfl⟩
    exact (csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ (hf X hx))).trans
      Cardinal.mk_image_le

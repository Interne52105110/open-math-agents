import OMAStatements.S_arxiv_1801_04636
import Mathlib

/-!
A point of the truncated set lies in K and its whole orbit stays below t. Its supremum is
therefore at most t, and so is its limsup, the sequence being bounded below because the
orbit stays in the compact set K on which the continuous f is bounded below.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    obtain ⟨m, hm⟩ := hK.bddBelow_image hf.continuousOn
    have hlow : ∀ n : ℕ, m ≤ f (OMA.S_arxiv_1801_04636.orbit (n : ℤ) x) :=
      fun n => hm ⟨_, hinv x hxK n, rfl⟩
    exact Filter.limsup_le_of_le
      (Filter.IsBoundedUnder.isCoboundedUnder_le (Filter.isBoundedUnder_of ⟨m, hlow⟩))
      (Filter.Eventually.of_forall (fun n => hxt n))
  · rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    exact ⟨⟨x, hxK, rfl⟩, ciSup_le (fun n => hxt n)⟩

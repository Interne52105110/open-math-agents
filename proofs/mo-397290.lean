import OMAStatements.S_mo_397290
import Mathlib

/-!
A point in the intersection over `s` lies in the intersection over any subset; a point in
the intersection of the `V j` lies in every `U (r j)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_397290.main := by
  refine ⟨?_, ?_⟩
  · intro X I U s t hts hs
    have hs' : (⋂ i ∈ s, U i).Nonempty := hs
    obtain ⟨x, hx⟩ := hs'
    show (⋂ i ∈ t, U i).Nonempty
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter₂] at hx ⊢
    exact fun i hi => hx i (hts hi)
  · intro X I J _ U V r hVU s hs
    have hs' : (⋂ j ∈ s, V j).Nonempty := hs
    obtain ⟨x, hx⟩ := hs'
    show (⋂ i ∈ Finset.image r s, U i).Nonempty
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter₂] at hx ⊢
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hVU j (hx j hj)

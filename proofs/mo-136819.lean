import OMAStatements.S_mo_136819
import Mathlib

/-!
A proper face misses a coordinate, and every lifted face misses the last coordinate.
-/

open OMA.S_mo_136819 in
theorem OMA.solution : type_of% @OMA.S_mo_136819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N
    constructor
    · unfold boundaryComplex
      rw [Finset.card_erase_of_mem (by simp)]
      simp
    · intro σ hσ τ hτ
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      intro h
      subst τ
      exact (Finset.mem_erase.mp hσ).1 (Finset.Subset.antisymm (Finset.subset_univ _) hτ)
  · intro N K hK
    constructor
    · intro σ hσ
      exact Finset.mem_erase.mpr ⟨fun h => hK (h ▸ hσ), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    · rintro x ⟨hx, hs, σ, hσ, ht⟩
      refine ⟨hx, hs, ?_⟩
      by_contra! h
      have he : σ = Finset.univ := Finset.eq_univ_of_forall fun i => ht i (h i)
      exact hK (he ▸ hσ)
  · intro N K τ hτ
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hτ
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    intro he
    have hm : Fin.last N ∈ σ.image Fin.castSucc := he.symm ▸ Finset.mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact Fin.castSucc_ne_last i hi

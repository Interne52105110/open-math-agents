import OMAStatements.S_mo_438959
import Mathlib

/-!
The allowed subsets form the finset interval between the endpoint pair and the whole interval.
-/

open OMA.S_mo_438959 in
theorem OMA.solution : type_of% @OMA.S_mo_438959.main := by
  intro n i j
  have eq : mappingSet n i j = Finset.Icc ({i, j} : Finset (Fin n)) (Finset.Icc i j) := by
    ext s
    simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_Icc, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [and_assoc]
    simp only [Finset.subset_iff, Finset.mem_Icc]
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp
  · intro h
    have hs : ({i,j} : Finset (Fin n)) ⊆ Finset.Icc i j := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨le_rfl, h.le⟩, h.le, le_rfl⟩
    rw [Finset.card_Icc_finset hs, Fin.card_Icc]
    simp only [Finset.card_insert_of_notMem (show i ∉ ({j} : Finset (Fin n)) by simp [h.ne]),
      Finset.card_singleton]
    congr 1
    omega
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    exact h.not_ge (Finset.mem_Icc.mp (hu (hl (by simp : i ∈ ({i,j} : Finset (Fin n)))))).2

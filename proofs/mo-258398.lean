import OMAStatements.S_mo_258398
import Mathlib

/-!
The empty set and the whole space witness the printed condition everywhere.
In the Sierpinski space every closed neighborhood of True contains False.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  intro h
  have : RegularSpace Prop := (h Prop).mpr fun x U _ _ =>
    ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.mem_univ x, Set.empty_inter _, Set.union_univ _⟩
  obtain ⟨V, hv, hc, hs⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_singleton_true.mem_nhds (Set.mem_singleton True))
  have hf : False ∈ Vᶜ := fun he => (show False = True from hs he).mpr trivial
  have hn := hc.isOpen_compl.mem_nhds hf
  rw [nhds_false, Filter.mem_top] at hn
  exact (show True ∈ Vᶜ from by rw [hn]; exact Set.mem_univ True) (mem_of_mem_nhds hv)

import OMAStatements.S_mo_196166
import Mathlib

/-!
Every point off the diagonal has an open neighborhood obtained from a covering rectangle.
-/

theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U ho hu
  refine ⟨fun h _ _ => h.preimage continuous_subtype_val, ?_⟩
  intro h
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  have cover (x : X) : ∃ i, x ∈ U i :=
    Set.mem_iUnion.mp (hu.symm ▸ Set.mem_univ x : x ∈ ⋃ i, U i)
  obtain ⟨i, hi⟩ := cover p.1
  obtain ⟨j, hj⟩ := cover p.2
  have hop := ((ho i).prod (ho j)).isOpenMap_subtype_val _ (h i j).isOpen_compl
  refine ⟨_, ?_, hop, ⟨⟨p, hi, hj⟩, hp, rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hq

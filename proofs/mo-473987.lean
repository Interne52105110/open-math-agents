import OMAStatements.S_mo_473987
import Mathlib

/-!
The finite locus is the complement of the closed infinity fiber. For the converse use the open complement of the closure as the second open set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_473987.main := by
  constructor
  · intro X _ f hf h
    refine ⟨OnePoint.isOpen_range_coe.preimage hf, ?_⟩
    rw [← compl_compl (Set.range ((↑) : ℂ → OnePoint ℂ)), OnePoint.compl_range_coe,
      Set.preimage_compl, ← interior_eq_empty_iff_dense_compl]
    rwa [(isClosed_singleton.preimage hf).closure_eq] at h
  · intro X _
    constructor
    · intro _ U V hu hv h
      exact ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen h hu hv
    · intro h
      refine ⟨fun U hu => ?_⟩
      have hd := h U (closure U)ᶜ hu isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure)
      rw [closure_compl] at hd
      exact isOpen_iff_mem_nhds.mpr fun x hx => mem_interior_iff_mem_nhds.mp
        (Classical.byContradiction fun hn => Set.disjoint_left.mp hd hx hn)

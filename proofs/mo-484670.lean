import OMAStatements.S_mo_484670
import Mathlib

/-!
Use the Laplacian quadratic form and the characterization of its kernel
by reachability. In a connected graph all vertices reach a fixed vertex.
-/

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  refine ⟨G.isSymm_lapMatrix ℝ, ?_, G.lapMatrix_mulVec_const_eq_zero,
    fun _ => G.lapMatrix_mulVec_eq_zero_iff_forall_adj, ?_⟩
  · intro x
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x]
    constructor
    · ring
    · positivity
  · intro h x
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro p
      obtain ⟨v⟩ := h.nonempty
      exact ⟨x v, fun u => p u v (h u v)⟩
    · rintro ⟨c, hc⟩ u v _
      exact (hc u).trans (hc v).symm

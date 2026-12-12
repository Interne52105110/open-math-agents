import OMAStatements.S_mo_280625
import Mathlib

/-!
Take the centralizer of the range of the underlying matrices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  intro G F _ _ n ρ
  refine ⟨Subalgebra.centralizer F (Set.range fun g => (ρ g : Matrix (Fin n) (Fin n) F)), ?_⟩
  ext φ
  simp only [SetLike.mem_coe, Subalgebra.mem_centralizer_iff, Set.forall_mem_range,
    Set.mem_ofPred_eq]

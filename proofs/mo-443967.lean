import OMAStatements.S_mo_443967
import Mathlib

/-!
A homomorphism to a commutative group kills every commutator, hence the commutator subgroup lies
in its kernel (Abelianization.commutator_subset_ker).
-/

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact (MonoidHom.mem_ker).1 (Abelianization.commutator_subset_ker χ hg)

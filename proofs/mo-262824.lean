import OMAStatements.S_mo_262824
import Mathlib

/-!
Lift each element to the tensor algebra. Commutation with the generators
extends to sums and products, and scalars commute automatically.
-/

open UniversalEnvelopingAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_262824.main := by
  intro R L _ _ _ z
  rw [Subring.mem_center_iff]
  constructor
  · intro h x
    exact (h (ι R x)).symm
  intro h y
  obtain ⟨a, rfl⟩ : ∃ a, mkAlgHom R L a = y := Quotient.exists_rep y
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι x => exact (h x).symm
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, mul_add]

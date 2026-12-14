import OMAStatements.S_mo_103107
import Mathlib

/-!
Testing the integral against the indicator of the identity shows that it
vanishes elsewhere. Each conjugation preserves the identity coefficient.
-/

open OMA.S_mo_103107 in
theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have eval (y : MonoidAlgebra k G) : Tlin T y = y.coeff 1 * T 1 := by
    unfold Tlin
    refine Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) ?_
    intro g _ hg
    have ht : T g = 0 := by
      simpa [hg] using hT (fun a => if a = 1 then 0 else 1) g
    rw [ht, mul_zero]
  rw [eval, eval, ← mul_assoc]
  congr 1
  unfold ad eps
  let atOne : MonoidAlgebra k G →+ k :=
    { toFun := fun y => y.coeff 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change atOne (∑ g, h.coeff g •
    (MonoidAlgebra.single g 1 * x * MonoidAlgebra.single g⁻¹ 1)) = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  change (h.coeff g • (MonoidAlgebra.single g 1 * x *
    MonoidAlgebra.single g⁻¹ 1)).coeff 1 = _
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    inv_inv, one_mul, inv_mul_cancel, mul_one]

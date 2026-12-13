import OMAStatements.S_mo_365136
import Mathlib

/-!
Lift inversion into the opposite group algebra.
Check the involution on basis terms and extend by additivity.
-/

open MonoidAlgebra MulOpposite in
theorem OMA.solution : type_of% @OMA.S_mo_365136.main := by
  intro k G _ _
  let f : G →* (MonoidAlgebra k G)ᵐᵒᵖ :=
    { toFun := fun g => op (single g⁻¹ 1)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := by
        intro a b
        rw [← op_mul, single_mul_single, mul_one, mul_inv_rev] }
  let F := lift k (MonoidAlgebra k G)ᵐᵒᵖ G f
  have hs (g : G) (c : k) : F (single g c) = op (single g⁻¹ c) := by
    rw [show F = lift k (MonoidAlgebra k G)ᵐᵒᵖ G f from rfl, lift_single]
    change op (c • single g⁻¹ (1 : k)) = _
    rw [smul_single', mul_one]
  have hi (x : MonoidAlgebra k G) : unop (F (unop (F x))) = x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single g c => simp [hs]
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      exact (hi x).symm.trans ((congrArg (fun z => unop (F (unop z))) h).trans (hi y))
    · intro y
      exact ⟨unop (F (unop y)), unop_injective (hi (unop y))⟩
  exact ⟨AlgEquiv.ofBijective F hb, hs, hi⟩

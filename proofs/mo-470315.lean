import OMAStatements.S_mo_470315
import Mathlib

/-!
The action gives additive automorphisms, which transport the basis of the monoid algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  let e (g : G) := DistribMulAction.toAddEquiv M g
  let φ : G →* (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M) :=
    { toFun := fun g => AddMonoidAlgebra.domCongr k k (e g)
      map_one' := by
        rw [show e 1 = AddEquiv.refl M from AddEquiv.ext (one_smul _),
          AddMonoidAlgebra.domCongr_refl]
        rfl
      map_mul' := by
        intro g h
        rw [show e (g * h) = (e h).trans (e g) from AddEquiv.ext (mul_smul g h),
          ← AddMonoidAlgebra.trans_domCongr_domCongr]
        rfl }
  exact ⟨φ, fun g m r => by
    change AddMonoidAlgebra.domCongr k k (e g) (AddMonoidAlgebra.single m r) = _
    exact AddMonoidAlgebra.domCongr_single (R := k) (A := k) (e g) m r⟩

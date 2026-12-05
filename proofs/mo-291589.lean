import OMAStatements.S_mo_291589
import Mathlib

/-!
The valuation plays no role. Let r be restriction to the normal extension E. Its kernel is the
fixing subgroup of E, so I' is the kernel of r restricted to I: it is normal, and I ⧸ I' embeds
in the finite group of K-automorphisms of E.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291589.main := by
  intro K _ _ _ _ E _ _ Γ _ v _ I I'
  let r := (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) E).comp I.subtype
  have hI' : I' = r.ker := by
    change E.fixingSubgroup.subgroupOf I = r.ker
    rw [← IntermediateField.restrictNormalHom_ker E]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hI']
    exact MonoidHom.normal_ker r
  · rw [hI']
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange r).toEquiv.symm

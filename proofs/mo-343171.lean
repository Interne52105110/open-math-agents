import OMAStatements.S_mo_343171
import Mathlib

/-!
The cut relations give cancellation in the quotient. Extend the invariant
freely, then descend it because every generating relation maps to zero.
-/

open OMA.S_mo_343171 FreeAbelianGroup in
theorem OMA.solution : type_of% @OMA.S_mo_343171.main := by
  intro S
  constructor
  · intro X Y Z U V h k e
    have kill (r : FreeAbelianGroup (Variety S)) (hr : r ∈ relations S) :
        QuotientAddGroup.mk' (relations S) r = 0 :=
      (QuotientAddGroup.eq_zero_iff r).mpr hr
    have a := kill _ (AddSubgroup.subset_closure (Or.inr ⟨X,Y,U,h,rfl⟩))
    have b := kill _ (AddSubgroup.subset_closure (Or.inr ⟨X,Z,V,k,rfl⟩))
    have c := kill _ (AddSubgroup.subset_closure (Or.inl ⟨U,V,e,rfl⟩))
    simp only [map_sub] at a b c
    unfold cls
    exact sub_right_injective (((sub_eq_zero.mp a).trans (sub_eq_zero.mp c)).trans
      (sub_eq_zero.mp b).symm)
  · intro A _ μ hi hc
    let f : FreeAbelianGroup (Variety S) →+ A := FreeAbelianGroup.lift μ
    have h : relations S ≤ f.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro r (⟨X,Y,e,rfl⟩ | ⟨X,Y,U,e,rfl⟩)
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        simp [f, hi X Y e]
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        simp [f, hc X Y U e]
    refine ⟨QuotientAddGroup.lift _ f h, fun X => ?_⟩
    change f (of X) = μ X
    simp [f]


import OMAStatements.S_mo_275163
import Mathlib

/-!
Restrict each chain map to cycles and descend to the quotient. Both homotopies give boundaries on cycles.
-/

open OMA.S_mo_275163 in
theorem OMA.solution : type_of% @OMA.S_mo_275163.main := by
  intro Ω D _ _ d e i R A B hi hr ha hb p
  let f : (d (p+1)).ker →+ (e (p+1)).ker :=
    { toFun := fun z => ⟨i (p+1) z.val, by
        change e _ (i _ _) = 0
        rw [hi, z.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (i _))
      map_add' := fun x y => Subtype.ext (map_add (i _) x.val y.val) }
  let g : (e (p+1)).ker →+ (d (p+1)).ker :=
    { toFun := fun z => ⟨R (p+1) z.val, by
        change d _ (R _ _) = 0
        rw [hr, z.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (R _))
      map_add' := fun x y => Subtype.ext (map_add (R _) x.val y.val) }
  let F := QuotientAddGroup.map (coboundarySubgroup d p) (coboundarySubgroup e p) f (by
    rintro z ⟨y, hy⟩
    exact ⟨i p y, (hi p y).trans (congrArg (i (p+1)) hy)⟩)
  let G := QuotientAddGroup.map (coboundarySubgroup e p) (coboundarySubgroup d p) g (by
    rintro z ⟨y, hy⟩
    exact ⟨R p y, (hr p y).trans (congrArg (R (p+1)) hy)⟩)
  have l : Function.LeftInverse G F := by
    intro x
    refine QuotientAddGroup.induction_on x fun z => ?_
    change QuotientAddGroup.mk (g (f z)) = (QuotientAddGroup.mk z : Cohom d p)
    symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨A p z.val, ?_⟩
    have h := ha p z.val
    rw [z.property, map_zero, add_zero] at h
    exact h.symm
  have r : Function.RightInverse G F := by
    intro x
    refine QuotientAddGroup.induction_on x fun z => ?_
    change QuotientAddGroup.mk (f (g z)) = (QuotientAddGroup.mk z : Cohom e p)
    symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨B p z.val, ?_⟩
    have h := hb p z.val
    rw [z.property, map_zero, add_zero] at h
    exact h.symm
  exact ⟨{ toFun := F, invFun := G, left_inv := l, right_inv := r,
           map_add' := map_add F }, fun _ => rfl⟩

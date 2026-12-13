import OMAStatements.S_mo_365592
import Mathlib

/-!
Transport both equalities through the adjunction. Naturality of the unit and of the given maps then gives the two squares.
-/

open OMA.S_mo_365592 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_365592.main := by
  intro C D S _ _ _ A B F L adj σ hd hs
  constructor
  · intro c c' f s
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    simp only [oplaxMap, Equiv.apply_symm_apply, Category.assoc]
    rw [← hd, ← Category.assoc, ← Category.assoc]
    have h := congrArg (fun t => (A.map t).app s) (adj.unit.naturality f)
    simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, NatTrans.comp_app] at h
    rw [h]
  · intro c s s' g
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    simp only [oplaxMap, Equiv.apply_symm_apply, Category.assoc]
    rw [← hs, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t => t ≫ σ (L.obj c) s') ((A.map (adj.unit.app c)).naturality g)

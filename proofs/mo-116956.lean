import OMAStatements.S_mo_116956
import Mathlib

/-!
Restrict a partition along an inclusion, intersecting its chosen opens with the smaller domain. In the converse direction choose one covering open per point and take a subordinate partition.
-/

open OMA.S_mo_116956 CategoryTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_116956.main := by
  intro X _
  classical
  let K : Coverage (Opens X) := {
    coverings := fun _ => {S | IsNumerablePresieve S}
    pullback := by
      intro U V g S hS
      obtain ⟨ι, f, hf⟩ := hS
      let i : V → U := fun x => ⟨x.val, g.le x.property⟩
      have hi : Continuous i := continuous_subtype_val.subtype_mk _
      let t : PartitionOfUnity ι V := {
        toFun := fun j => ⟨fun x => f j (i x), (f j).continuous.comp hi⟩
        locallyFinite' := by
          intro x
          obtain ⟨s, hs, hfin⟩ := f.locallyFinite (i x)
          refine ⟨i ⁻¹' s, hi.continuousAt hs, hfin.subset ?_⟩
          rintro j ⟨y, hy, hys⟩
          exact ⟨i y, hy, hys⟩
        nonneg' := fun j x => f.nonneg' j (i x)
        sum_eq_one' := fun x _ => f.sum_eq_one' (i x) (Set.mem_univ _)
        sum_le_one' := fun x => f.sum_le_one' (i x) }
      let T : Presieve V := fun {W} _ => ∃ (Z : Opens X) (a : Z ⟶ U), S a ∧ W ≤ Z
      refine ⟨T, ⟨ι, t, ?_⟩, ?_⟩
      · intro j
        obtain ⟨Z, a, ha, hz⟩ := hf j
        refine ⟨V ⊓ Z, homOfLE inf_le_left, ⟨Z, a, ha, inf_le_right⟩, ?_⟩
        intro x hx
        exact ⟨x.property, hz (tsupport_comp_subset_preimage (f j) hi hx)⟩
      · rintro W b ⟨Z, a, ha, hw⟩
        exact ⟨Z, homOfLE hw, a, ha, Subsingleton.elim _ _⟩ }
  have le : K.toGrothendieck ≤ Opens.grothendieckTopology X := by
    apply ((Coverage.gi (Opens X)).gc K (Opens.grothendieckTopology X)).mpr
    intro U S hs
    obtain ⟨ι, f, hf⟩ := hs
    intro x hx
    obtain ⟨j, hj⟩ := f.exists_pos (Set.mem_univ (⟨x, hx⟩ : U))
    obtain ⟨V, g, hg, hv⟩ := hf j
    exact ⟨V, g, Sieve.le_generate S V g hg, hv (subset_closure (show
      (⟨x, hx⟩ : U) ∈ Function.support (f j) from hj.ne'))⟩
  refine ⟨K, fun _ _ => Iff.rfl, le, ?_⟩
  intro hX hU
  refine le_antisymm le ?_
  intro U S hs
  apply K.mem_toGrothendieck_sieves_of_superset (R := S.arrows) le_rfl
  have cov (x : U) : ∃ (V : Opens X) (g : V ⟶ U), S g ∧ x.val ∈ V := hs x x.property
  choose V g hV hx using cov
  let W (x : U) : Set U := Subtype.val ⁻¹' (V x : Set X)
  have ho (x : U) : IsOpen (W x) := (V x).isOpen.preimage continuous_subtype_val
  have hc : Set.univ ⊆ ⋃ x, W x := fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W ho hc
  exact ⟨U, f, fun x => ⟨V x, g x, hV x, hf x⟩⟩

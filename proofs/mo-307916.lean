import OMAStatements.S_mo_307916
import Mathlib

/-!
Near a point of the discrete preimage, isolate its image. Every point in the closure there must have that same image by the T1 property.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307916.main := by
  intro X Y _ _ _ D hd f hf h
  rw [Set.preimage_iUnion]
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  rw [isNowhereDense_iff_disjoint, Set.disjoint_left]
  intro y hy hi
  obtain ⟨U, hu, he⟩ := discreteTopology_subtype_iff'.mp (hd n) (f y) hy
  let V := interior (closure (f ⁻¹' D n)) ∩ f ⁻¹' U
  have hv : IsOpen V := isOpen_interior.inter (hu.preimage hf)
  have hyu : f y ∈ U ∩ D n := by rw [he]; exact rfl
  have eq (z : Y) (hz : z ∈ V) : f z = f y := by
    by_contra hn
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.mp (interior_subset hz.1)
      (f ⁻¹' (U ∩ {f y}ᶜ)) ((hu.inter isClosed_singleton.isOpen_compl).preimage hf)
      ⟨hz.2, hn⟩
    exact hw.2 (he ▸ (show f w ∈ U ∩ D n from ⟨hw.1, hw'⟩))
  obtain ⟨a, ha, b, hb, hab⟩ := h V hv ⟨y, hi, hyu.1⟩
  exact hab ((eq a ha).trans (eq b hb).symm)

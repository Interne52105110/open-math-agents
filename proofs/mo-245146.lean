import OMAStatements.S_mo_245146
import Mathlib

/-!
Compactness gives finitely many representatives for the action on the generators
modulo the open submodule. Adjoin their images and use the group law for stability.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  classical
  intro G R V _ _ _ _ _ _ _ _ ρ he hm hc L hf ho
  obtain ⟨s,hs⟩ := hf
  let U (g : G) := ⋂ x ∈ s, {h : G | ρ h x - ρ g x ∈ L}
  have op (g) : IsOpen (U g) := by
    apply isOpen_biInter_finset
    intro x _
    exact ho.preimage ((hc x).sub continuous_const)
  have cover : Set.univ ⊆ ⋃ g, U g := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iInter₂.mpr fun x _ =>
      show ρ g x - ρ g x ∈ L by rw [sub_self]; exact L.zero_mem⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op cover
  let S : Set V := (fun p : G × V => ρ p.1 p.2) '' (↑(t ×ˢ s) : Set (G × V))
  let M := L ⊔ Submodule.span R S
  have le : L ≤ M := le_sup_left
  have gen (g : G) (x : V) (hx : x ∈ s) : ρ g x ∈ M := by
    obtain ⟨h,hh,hu⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
    have d : ρ g x - ρ h x ∈ L := Set.mem_iInter₂.mp hu x hx
    have e : ρ h x ∈ Submodule.span R S := Submodule.subset_span
      ⟨(h,x),Finset.mem_product.mpr ⟨hh,hx⟩,rfl⟩
    have incl : Submodule.span R S ≤ M := le_sup_right
    have a := M.add_mem (le d) (incl e)
    rwa [sub_add_cancel] at a
  have stable (g) : M ≤ M.comap (ρ g) := by
    apply sup_le
    · rw [← hs]
      exact Submodule.span_le.mpr fun x hx => gen g x hx
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨h,x⟩,hp,rfl⟩
      change ρ g (ρ h x) ∈ M
      rw [← hm]
      exact gen _ _ (Finset.mem_product.mp hp).2
  refine ⟨M,le,Submodule.FG.sup ⟨s,hs⟩ (Submodule.fg_span
    ((Finset.finite_toSet _).image _)),?_,?_⟩
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun y => y - x) ⁻¹' (L : Set V),?_,
      ho.preimage (continuous_id.sub continuous_const),?_⟩
    · intro y hy
      have a := M.add_mem (le (show y - x ∈ L from hy)) hx
      rwa [sub_add_cancel] at a
    · change x - x ∈ L
      rw [sub_self]
      exact L.zero_mem
  · intro g x
    refine ⟨fun h => ?_,fun h => stable g h⟩
    have e : ρ g⁻¹ (ρ g x) ∈ M := stable g⁻¹ h
    rwa [← hm,inv_mul_cancel,he] at e

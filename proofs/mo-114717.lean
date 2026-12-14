import OMAStatements.S_mo_114717
import Mathlib

/-!
Decompose preimages along the kernel and its orthogonal complement. The restriction is bijective, so its inverse supplies the section.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  intro E F _ _ _ _ _ h sur
  let K := LinearMap.ker h
  have hc : IsCompl K Kᗮ := K.isCompl_orthogonal
  have bij : Function.Bijective (h.domRestrict Kᗮ) := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply Submodule.disjoint_def.mp hc.disjoint
      · exact LinearMap.mem_ker.mpr ((map_sub h _ _).trans (sub_eq_zero.mpr he))
      · exact Kᗮ.sub_mem x.property y.property
    · intro y
      obtain ⟨x, rfl⟩ := sur y
      have hx : x ∈ K ⊔ Kᗮ := by rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨b, hb⟩, ?_⟩
      rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
      rfl
  let e := LinearEquiv.ofBijective _ bij
  refine ⟨hc, bij, Kᗮ.subtype.comp e.symm.toLinearMap, ?_, ?_⟩
  · apply LinearMap.ext
    intro y
    exact e.apply_symm_apply y
  · apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩

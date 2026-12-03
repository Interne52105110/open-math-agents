import OMAStatements.S_arxiv_1905_01868
import Mathlib

/-!
The right adjoint `extend` is fully faithful because the counit is invertible, and `incl` is
fully faithful because the unit is invertible. A lift is therefore `extend.map g` for a unique
`g`, and the required equation says, through the hom-set bijection of the first adjunction, that
`g ≫ counit = rest.map τ`. Composing with the given isomorphism and using full faithfulness of
`incl`, such `g` correspond to maps `k` out of `W` whose transpose under the second adjunction is
a fixed map; there is exactly one.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx coassembly assembly h1 h2 X Y W φ τ
  have := h1
  have := h2
  obtain ⟨ffE⟩ : Nonempty extend.FullyFaithful := ⟨coassembly.fullyFaithfulROfIsIsoCounit⟩
  obtain ⟨ffI⟩ : Nonempty incl.FullyFaithful := ⟨assembly.fullyFaithfulLOfIsIsoUnit⟩
  have key : ∀ g : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y)),
      (coassembly.unit.app X ≫ extend.map g ≫ extend.map (assembly.counit.app (rest.obj Y)) =
        τ ≫ coassembly.unit.app Y) ↔ g ≫ assembly.counit.app (rest.obj Y) = rest.map τ := by
    intro g
    have e1 : coassembly.unit.app X ≫ extend.map g ≫
        extend.map (assembly.counit.app (rest.obj Y)) =
        coassembly.homEquiv X (rest.obj Y) (g ≫ assembly.counit.app (rest.obj Y)) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp]
    have e2 : τ ≫ coassembly.unit.app Y = coassembly.homEquiv X (rest.obj Y) (rest.map τ) := by
      rw [Adjunction.homEquiv_unit]
      exact coassembly.unit.naturality τ
    rw [e1, e2]
    exact (coassembly.homEquiv X (rest.obj Y)).apply_eq_iff_eq
  refine ⟨extend.map (φ.inv ≫
    incl.map (assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ))), ?_, ?_⟩
  · refine (key _).mpr ?_
    have h := (assembly.homEquiv W (rest.obj Y)).symm_apply_apply (φ.hom ≫ rest.map τ)
    rw [Adjunction.homEquiv_counit] at h
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f : incl.obj W ⟶ rest.obj Y => φ.inv ≫ f) h).trans
        (Iso.inv_hom_id_assoc φ (rest.map τ)))
  · intro lift hl
    obtain ⟨g, rfl⟩ : ∃ g, extend.map g = lift := ⟨ffE.preimage lift, ffE.map_preimage lift⟩
    have hg := (key g).mp hl
    have hgeq : g = φ.inv ≫
        incl.map (assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ)) := by
      obtain ⟨k, hk⟩ : ∃ k, incl.map k = φ.hom ≫ g :=
        ⟨ffI.preimage (φ.hom ≫ g), ffI.map_preimage (φ.hom ≫ g)⟩
      have hk2 : k = assembly.homEquiv W (rest.obj Y) (φ.hom ≫ rest.map τ) :=
        (Equiv.symm_apply_eq _).mp (by
          rw [Adjunction.homEquiv_counit, hk, Category.assoc, hg])
      rw [← hk2, hk, Iso.inv_hom_id_assoc]
    rw [hgeq]

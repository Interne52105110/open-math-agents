import OMAStatements.S_mo_477164
import Mathlib

/-!
Part 1: a summand inclusion gives the retraction, inclusion and projection of the
complement; conversely the maps `lift r p` and `desc f i` are inverse isomorphisms
(using `f ≫ p = 0` and `i ≫ r = 0`, which follow from the idempotent relations).
Part 2: `mor₃ = 0` iff `mor₁` is mono; a summand inclusion is split mono, and when
`mor₃ = 0` Mathlib gives the isomorphism with the biproduct. A retraction up to an
invertible multiple of the identity also makes `mor₁` split mono.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ _ B C f
    constructor
    · rintro ⟨D, e, he⟩
      have hf : f = biprod.inl ≫ e.inv := by rw [← he]; simp
      subst hf
      refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, ?_, ?_, ?_⟩
      · simp
      · simp
      · have h : e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv = 𝟙 C := by
          rw [biprod.total, Category.id_comp, e.hom_inv_id]
        rw [Preadditive.add_comp, Preadditive.comp_add] at h
        rw [← h]
        simp only [Category.assoc]
        abel
    · rintro ⟨r, D, i, p, h1, h2, h3⟩
      have fpi : f ≫ p ≫ i = 0 := by
        rw [h3, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h1, Category.id_comp,
          sub_self]
      have fp : f ≫ p = 0 := by
        calc f ≫ p = f ≫ p ≫ i ≫ p := by rw [h2, Category.comp_id]
          _ = 0 := by rw [reassoc_of% fpi, zero_comp]
      have irf : i ≫ r ≫ f = 0 := by
        have h4 : i ≫ p ≫ i = i ≫ (𝟙 C - r ≫ f) := by rw [h3]
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc i p i, h2,
          Category.id_comp] at h4
        exact sub_eq_self.mp h4.symm
      have ir : i ≫ r = 0 := by
        calc i ≫ r = i ≫ r ≫ f ≫ r := by rw [h1, Category.comp_id]
          _ = 0 := by rw [reassoc_of% irf, zero_comp]
      let e : C ≅ B ⊞ D :=
        { hom := biprod.lift r p
          inv := biprod.desc f i
          hom_inv_id := by rw [biprod.lift_desc, h3]; abel
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · simp [h1]
              · simp [fp]
            · apply biprod.hom_ext
              · simp [ir]
              · simp [h2] }
      refine ⟨D, e, ?_⟩
      show f ≫ biprod.lift r p = biprod.inl
      apply biprod.hom_ext
      · simp [h1]
      · simp [fp]
  · intro T _ _ _ _ _ _ t ht
    have key : t.mor₃ = 0 → OMA.S_mo_477164.IsSummandInclusion t.mor₁ := fun h => by
      obtain ⟨e, he, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang t ht h
      exact ⟨_, e, he⟩
    have monoCase : Mono t.mor₁ → t.mor₃ = 0 := (t.mor₃_eq_zero_iff_mono₁ ht).2
    refine ⟨⟨fun hs => ?_, key⟩, ?_⟩
    · obtain ⟨D, e, he⟩ := hs
      have : IsSplitMono t.mor₁ :=
        IsSplitMono.mk' ⟨e.hom ≫ biprod.fst, by rw [← Category.assoc, he, biprod.inl_fst]⟩
      exact monoCase inferInstance
    · intro n r hr hiso
      have : IsSplitMono t.mor₁ :=
        IsSplitMono.mk' ⟨r ≫ inv (n • 𝟙 t.obj₁), by rw [← Category.assoc, hr, IsIso.hom_inv_id]⟩
      exact key (monoCase inferInstance)

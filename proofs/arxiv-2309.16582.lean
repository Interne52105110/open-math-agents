import OMAStatements.S_arxiv_2309_16582
import Mathlib

/-!
# Orthogonality for the two adjoints of the null-subcategory inclusion

Both equivalences follow from the orthogonality characterisation of the two halves of a
t-structure (`TStructure.isLE_iff_orthogonal`, `TStructure.isGE_iff_orthogonal`), transported
through the hom-set bijections of the two adjunctions. The bijections send zero to zero in the
direction that only uses the additive inclusion functor, which is all that is needed.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16582.main := by
  intro D B _ _ _ F L R leftAdj rightAdj _ _ _ _ t E k
  constructor
  · rw [t.isLE_iff_orthogonal k (k + 1) rfl]
    have h0 : ∀ C, leftAdj.homEquiv E C 0 = 0 := by
      intro C
      rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    constructor
    · intro h C hC f
      have h1 := h C ((leftAdj.homEquiv E C).symm f) hC
      rw [← (leftAdj.homEquiv E C).apply_symm_apply f, h1, h0]
    · intro h Y f hY
      apply (leftAdj.homEquiv E Y).injective
      rw [h0]
      exact h Y hY _
  · rw [t.isGE_iff_orthogonal (k - 1) k (by lia)]
    have h0 : ∀ C, (rightAdj.homEquiv C E).symm 0 = 0 := by
      intro C
      rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
    constructor
    · intro h C hC f
      have h1 := h C (rightAdj.homEquiv C E f) hC
      rw [← (rightAdj.homEquiv C E).symm_apply_apply f, h1, h0]
    · intro h Y f hY
      apply (rightAdj.homEquiv Y E).symm.injective
      rw [h0]
      exact h Y hY _

import OMAStatements.S_mo_316981
import Mathlib

/-!
Openness gives a dense inverse image, so the closed immersion is surjective.
Its base change is therefore a surjective embedding.
-/

open OMA.S_mo_316981 CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology in
theorem OMA.solution : type_of% @OMA.S_mo_316981.main := by
  intro S S' X X' f g _ U i _ hd hi Y j
  have dense : Dense (Set.range i) := (hd.preimage (pullback.snd f g).isOpenMap).mono hi
  have sur : Surjective i := by
    constructor
    rw [← Set.range_eq_univ, ← (i.isClosedEmbedding.isClosed_range.closure_eq), dense.closure_eq]
  let p := pullback.fst j i
  have hp : Function.Surjective p := (pullback.fst j i).surjective
  have he : IsEmbedding p := (pullback.fst j i).isClosedEmbedding.isEmbedding
  refine ⟨isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he, hp⟩, ?_⟩
  rw [preconnectedSpace_iff_univ, preconnectedSpace_iff_univ,
    ← he.isInducing.isPreconnected_image, Set.image_univ, Set.range_eq_univ.mpr hp]

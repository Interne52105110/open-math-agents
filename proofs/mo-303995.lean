import OMAStatements.S_mo_303995
import Mathlib

/-!
Every closed subset `A` has the lifting property. If `L` is clopen in `A`, the images of `L` and
of its complement are disjoint closed subsets of the ambient space, and in a compact Hausdorff
totally disconnected space there is a clopen set containing the first and disjoint from the
second. Its trace on `A` is `L`. Intersections and unions of two closed sets are closed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303995.main := by
  intro X _ _ _ _ Y Z hY hZ
  have key : ∀ A : Set X, IsClosed A → OMA.S_mo_303995.Lifts A := by
    intro A hA L hL
    have hemb : Topology.IsClosedEmbedding (Subtype.val : A → X) :=
      hA.isClosedEmbedding_subtypeVal
    have h1 : IsClosed (Subtype.val '' L) := hemb.isClosedMap _ hL.isClosed
    have h2 : IsClosed (Subtype.val '' Lᶜ) := hemb.isClosedMap _ hL.compl.isClosed
    have hsub : Subtype.val '' L ⊆ (Subtype.val '' Lᶜ)ᶜ := by
      rintro _ ⟨a, ha, rfl⟩
      rw [Set.mem_compl_iff]
      rintro ⟨b, hb, hab⟩
      exact hb (by
        rw [Subtype.val_injective hab]
        exact ha)
    obtain ⟨C, hC, hLC, hCU⟩ := exists_clopen_of_closed_subset_open h1 h2.isOpen_compl hsub
    refine ⟨C, hC, ?_⟩
    ext a
    constructor
    · intro ha
      by_contra haL
      exact (Set.mem_compl_iff _ _).mp (hCU ha) ⟨a, haL, rfl⟩
    · intro ha
      exact hLC ⟨a, ha, rfl⟩
  exact ⟨key _ (hY.inter hZ), key _ (hY.union hZ)⟩

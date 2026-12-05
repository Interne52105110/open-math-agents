import OMAStatements.S_mo_361313
import Mathlib

/-!
Right composition is always continuous in the product topology, left composition by a continuous map
too. Hence the closure E of the range of `a` is closed under composition. Compactness of E is
equivalent to compactness of all orbit closures (evaluation maps for one direction, E is a closed
subset of a product of compact sets for the other). With a dense orbit that closure is all of X.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361313.main := by
  intro G X _ _ _ a ha hmul E
  have hR : ∀ q : X → X, Continuous (fun p : X → X => p ∘ q) := fun q =>
    continuous_pi fun x => continuous_apply (q x)
  have hA : ∀ g, ∀ q ∈ E, a g ∘ q ∈ E := by
    intro g q hq
    have hc : Continuous (fun p : X → X => a g ∘ p) :=
      continuous_pi fun x => (ha g).comp (continuous_apply x)
    exact map_mem_closure hc hq (by
      rintro _ ⟨h, rfl⟩
      exact ⟨g * h, hmul g h⟩)
  have hEc : IsClosed E := isClosed_closure
  have h3 : IsCompact E ↔ ∀ x, IsCompact (closure (Set.range (fun g => a g x))) := by
    constructor
    · intro hK x
      have hK' : IsCompact ((fun p : X → X => p x) '' E) := hK.image (continuous_apply x)
      refine hK'.of_isClosed_subset isClosed_closure ?_
      exact closure_minimal (by
        rintro _ ⟨g, rfl⟩
        exact ⟨a g, subset_closure ⟨g, rfl⟩, rfl⟩) hK'.isClosed
    · intro hK
      have hP : IsCompact (Set.pi Set.univ fun x => closure (Set.range (fun g => a g x))) :=
        isCompact_univ_pi hK
      refine hP.of_isClosed_subset hEc ?_
      exact closure_minimal (by
        rintro _ ⟨g, rfl⟩
        exact fun x _ => subset_closure ⟨g, rfl⟩) (isClosed_set_pi fun x _ => isClosed_closure)
  refine ⟨?_, fun q _ => hR q, h3, ?_⟩
  · intro p hp q hq
    have h1 : p ∘ q ∈ closure E := map_mem_closure (f := fun p : X → X => p ∘ q) (hR q) hp (by
      rintro _ ⟨g, rfl⟩
      exact hA g q hq)
    exact hEc.closure_subset h1
  · rintro ⟨x, hx⟩
    constructor
    · intro hK
      have h2 := h3.1 hK x
      rwa [hx.closure_range] at h2
    · intro hU
      have : CompactSpace X := isCompact_univ_iff.1 hU
      exact hEc.isCompact

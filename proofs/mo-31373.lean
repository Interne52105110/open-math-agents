import OMAStatements.S_mo_31373
import Mathlib

/-!
(1) A closed set whose image is everything contains the range of a section, and conversely the
closure of the range of a section is a closed set mapping onto Y.
(2) The set where s ∘ f agrees with the identity is closed (Hausdorff) and maps onto Y.
(3) The identity from discrete Bool to indiscrete Bool is quasi-irreducible but not closed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_31373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ f
    constructor
    · rintro ⟨hc, hsurj, hC⟩
      refine ⟨hc, hsurj, fun s hs => ?_⟩
      have h := hC (closure (Set.range s)) isClosed_closure
        (Set.eq_univ_of_forall fun y => ⟨s y, subset_closure (Set.mem_range_self y), hs y⟩)
      exact dense_iff_closure_eq.mpr h
    · rintro ⟨hc, hsurj, hd⟩
      refine ⟨hc, hsurj, fun C hC hfC => ?_⟩
      have hex : ∀ y, ∃ x ∈ C, f x = y := fun y => by
        have hy : y ∈ f '' C := hfC ▸ Set.mem_univ y
        exact hy
      choose s hsC hs using hex
      have hD := (hd s hs).closure_eq
      apply Set.eq_univ_of_univ_subset
      rw [← hD]
      exact closure_minimal (Set.range_subset_iff.mpr hsC) hC
  · intro X Y _ _ _ f s ⟨hf, _, hC⟩ hs hsf
    have hcl : IsClosed {x | s (f x) = x} := isClosed_eq (hs.comp hf) continuous_id
    have himg : f '' {x | s (f x) = x} = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨s y, by
        show s (f (s y)) = s y
        rw [hsf y], hsf y⟩
    have hU := hC _ hcl himg
    intro x
    have hx : x ∈ {x | s (f x) = x} := hU ▸ Set.mem_univ x
    exact hx
  · refine ⟨Bool, Bool, ⊥, ⊤, id, ⟨continuous_bot, Function.surjective_id, fun C _ h => ?_⟩, ?_⟩
    · rwa [Set.image_id] at h
    · intro hcm
      have h1 : @IsClosed Bool ⊥ {true} := @isClosed_discrete Bool ⊥ ⟨rfl⟩ {true}
      have h2 := hcm _ h1
      rw [Set.image_id] at h2
      have h3 := (@isOpen_compl_iff Bool {true} ⊤).mpr h2
      rcases (TopologicalSpace.isOpen_top_iff _).mp h3 with h | h
      · have h4 := congrArg (false ∈ ·) h
        simp at h4
      · have h4 := congrArg (true ∈ ·) h
        simp at h4

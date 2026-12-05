import OMAStatements.S_mo_353186
import Mathlib

/-!
Every tensor t in V ⊗ W contracts (through C) into maps whose values lie in the span of a finite
set of vectors (induction on t). Applied to coev 1, whose contraction is the identity, this makes
V = ℕ →₀ ℚ spanned by a finite set, which forces ℕ to be finite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, hC, hid⟩
  have key : ∀ t : TensorProduct ℚ (ℕ →₀ ℚ) W, ∃ s : Set (ℕ →₀ ℚ), s.Finite ∧
      ∀ x, C t x ∈ Submodule.span ℚ s := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, Set.finite_empty, fun x => by simp⟩
    | tmul v w =>
      exact ⟨{v}, Set.finite_singleton v, fun x => by
        rw [hC]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨s₁, hs₁, k₁⟩ := h₁
      obtain ⟨s₂, hs₂, k₂⟩ := h₂
      exact ⟨s₁ ∪ s₂, hs₁.union hs₂, fun x => by
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (k₁ x))
          (Submodule.span_mono Set.subset_union_right (k₂ x))⟩
  obtain ⟨s, hs, hsC⟩ := key (coev 1)
  have hspan : Submodule.span ℚ s = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have := hsC x
    rwa [hid, LinearMap.id_apply] at this
  exact @not_finite ℕ _ (finite_of_span_finite_eq_top_finsupp (R := ℚ) hs hspan)

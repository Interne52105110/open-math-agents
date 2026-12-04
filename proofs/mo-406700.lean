import OMAStatements.S_mo_406700
import Mathlib

/-! The composite `ℝ → A → B → ℝ` is the identity, so `A → B → ℝ` is onto a field and its kernel is the
maximal ideal of `A`. A non-unit of `A` therefore goes to `0` in `ℝ`, so its image in `B` is not a
unit. -/

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := by
  intro A B _ _ _ i p f
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hsurj : Function.Surjective (p.comp f) := by
    intro r
    refine ⟨i r, ?_⟩
    exact congrArg (fun φ : ℝ →+* ℝ => φ r)
      (Subsingleton.elim ((p.comp f).comp i) (RingHom.id ℝ))
  have hmax := RingHom.ker_isMaximal_of_surjective (p.comp f) hsurj
  have hker := IsLocalRing.eq_maximalIdeal hmax
  have hmem : a ∈ RingHom.ker (p.comp f) := by
    rw [hker]
    exact (IsLocalRing.mem_maximalIdeal a).mpr hna
  have hu : IsUnit (p (f a)) := ha.map p
  exact hu.ne_zero (RingHom.mem_ker.mp hmem)

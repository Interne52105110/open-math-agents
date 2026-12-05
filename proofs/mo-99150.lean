import OMAStatements.S_mo_99150
import Mathlib

/-!
For a nonconstant f, the map p ↦ p.comp f = aeval f p is injective (comp_eq_zero_iff), so
ℚ[X] is isomorphic to its range, which is adjoin ℚ {f}. Compose two such isomorphisms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  have key : ∀ f : Polynomial ℚ, f ≠ Polynomial.C (f.coeff 0) →
      Nonempty (Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {f}) := by
    intro f hf
    have inj : Function.Injective (Polynomial.aeval f : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      rw [← Polynomial.comp_eq_aeval, Polynomial.comp_eq_zero_iff] at hp
      rcases hp with hp | hp
      · exact hp
      · exact absurd hp.2 hf
    exact ⟨(AlgEquiv.ofInjective _ inj).trans (Subalgebra.equivOfEq _ _
      (Algebra.adjoin_singleton_eq_range_aeval ℚ f).symm)⟩
  intro f g hf hg
  obtain ⟨ef⟩ := key f hf
  obtain ⟨eg⟩ := key g hg
  exact ⟨ef.symm.trans eg⟩

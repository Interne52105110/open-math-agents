import OMAStatements.S_mo_111235
import Mathlib

/-!
For every complex embedding `σ` of a CM field, `σ (x * conj x) = σ x * conj (σ x) = ‖σ x‖ ^ 2`.
If all these squared norms equal `q`, injectivity of one embedding gives `x * conj x = q`;
conversely, applying `σ` to `x * conj x = q` gives `‖σ x‖ ^ 2 = q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_111235.main := by
  intro K _ _ _ _ p n q _ _ _
  have key : ∀ (σ : K →+* ℂ) (x : K),
      σ (x * NumberField.IsCMField.complexConj K x) = ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by
    intro σ x
    rw [map_mul, NumberField.IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    apply σ.injective
    rw [key, h σ, map_natCast]
    exact Complex.ofReal_natCast q
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun σ => ?_⟩
    have h1 := key σ x
    rw [h, map_natCast] at h1
    exact_mod_cast h1.symm

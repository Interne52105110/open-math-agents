import OMAStatements.S_mo_248389
import Mathlib

/-!
A countably generated sub-sigma-algebra `M` of the Borel sets of `ℝ` with measurable singletons is
countably separated, so the identity from the standard Borel space `ℝ` to `(ℝ, M)` is a measurable
embedding (Lusin-Souslin): every Borel set is `M`-measurable. For the entropy part, `f < ∞` almost
everywhere, and integrability for `volume.withDensity f` reduces to integrability of `f.toReal • g`.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  have hstd : StandardBorelSpace ℝ := inferInstance
  have P2 : ∀ f : ℝ → ℝ≥0∞, Measurable f → (∫⁻ x, f x ∂volume) = 1 →
      (Integrable (fun x ↦ -Real.log (f x).toReal) (volume.withDensity f) ↔
        Integrable (fun x ↦ (f x).toReal * Real.log (f x).toReal) volume) := by
    intro f hf h1
    have hlt : ∀ᵐ x ∂(volume : Measure ℝ), f x < ∞ :=
      ae_lt_top hf (by rw [h1]; exact ENNReal.one_ne_top)
    rw [integrable_withDensity_iff_integrable_smul' hf hlt]
    have e : (fun x ↦ (f x).toReal • -Real.log (f x).toReal) =
        -(fun x ↦ (f x).toReal * Real.log (f x).toReal) := by
      funext x
      simp only [smul_eq_mul, mul_neg, Pi.neg_apply]
    rw [e, integrable_neg_iff]
  have key : ∀ M : MeasurableSpace ℝ, M ≤ borel ℝ → @MeasurableSpace.CountablyGenerated ℝ M →
      @MeasurableSingletonClass ℝ M → M = borel ℝ := by
    intro M hM hcg hs
    refine le_antisymm hM ?_
    have hsep : @MeasurableSpace.CountablySeparated ℝ M := inferInstance
    have hmeas : @Measurable ℝ ℝ (borel ℝ) M id := fun s hs' => hM s hs'
    have he := @Measurable.measurableEmbedding ℝ ℝ M id hsep (borel ℝ) hstd hmeas
      Function.injective_id
    intro s hs'
    have := @MeasurableEmbedding.measurableSet_image' ℝ ℝ (borel ℝ) M id he s hs'
    rwa [Set.image_id] at this
  intro F G hF hG hcF hcG hsF hsG f hf h1
  exact ⟨key F hF hcF hsF, key G hG hcG hsG, P2 f hf h1⟩

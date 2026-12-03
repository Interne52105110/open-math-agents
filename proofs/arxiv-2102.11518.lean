import OMAStatements.S_arxiv_2102_11518
import Mathlib

/-!
The stabilizer of the reduced signature intersected with the stabilizer of Φ fixes the full
signature: on embeddings outside Φ one passes to the conjugate embedding, which lies in Φ, and
uses the invariance of q under conjugation. The Galois correspondence then turns this group
inclusion into the inclusion of fixed fields, since the fixed field of an intersection of
subgroups is the compositum of the fixed fields.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_11518.main := by
  intro E L _ _ _ _ _ _ c Φ n q hc hΦ hq _
  have hsub : OMA.S_arxiv_2102_11518.embeddingStabilizer (OMA.S_arxiv_2102_11518.reducedSignature Φ q) ⊓
      OMA.S_arxiv_2102_11518.embeddingStabilizer (fun τ => τ ∈ Φ) ≤
      OMA.S_arxiv_2102_11518.embeddingStabilizer (OMA.S_arxiv_2102_11518.signature Φ n q) := by
    intro σ hσ
    have h1 : ∀ τ, OMA.S_arxiv_2102_11518.reducedSignature Φ q (σ.toAlgHom.comp τ) =
        OMA.S_arxiv_2102_11518.reducedSignature Φ q τ := hσ.1
    have h2 : ∀ τ : E →ₐ[ℚ] L, (σ.toAlgHom.comp τ ∈ Φ) = (τ ∈ Φ) := hσ.2
    have hqσ : ∀ τ : E →ₐ[ℚ] L, τ ∈ Φ → q (σ.toAlgHom.comp τ) = q τ := by
      intro τ hτ
      have hστ : σ.toAlgHom.comp τ ∈ Φ := (h2 τ).symm ▸ hτ
      have := h1 τ
      simp only [OMA.S_arxiv_2102_11518.reducedSignature, if_pos hτ, if_pos hστ] at this
      exact this
    show ∀ τ, OMA.S_arxiv_2102_11518.signature Φ n q (σ.toAlgHom.comp τ) =
      OMA.S_arxiv_2102_11518.signature Φ n q τ
    intro τ
    by_cases hτ : τ ∈ Φ
    · have hστ : σ.toAlgHom.comp τ ∈ Φ := (h2 τ).symm ▸ hτ
      simp only [OMA.S_arxiv_2102_11518.signature, if_pos hτ, if_pos hστ]
      exact hqσ τ hτ
    · have hστ : σ.toAlgHom.comp τ ∉ Φ := fun h => hτ ((h2 τ) ▸ h)
      simp only [OMA.S_arxiv_2102_11518.signature, if_neg hτ, if_neg hστ]
      have hcc : (τ.comp c.toAlgHom).comp c.toAlgHom = τ := by
        ext x
        show τ (c (c x)) = τ x
        rw [hc x]
      have hτ' : τ.comp c.toAlgHom ∈ Φ := by
        rw [hΦ, hcc]
        exact hτ
      have key := hqσ _ hτ'
      rw [hq τ, ← AlgHom.comp_assoc, hq] at key
      rw [key]
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.fixedField
      (OMA.S_arxiv_2102_11518.embeddingStabilizer (OMA.S_arxiv_2102_11518.reducedSignature Φ q)) ⊔
      IntermediateField.fixedField
      (OMA.S_arxiv_2102_11518.embeddingStabilizer (fun τ => τ ∈ Φ))),
    IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField,
    IntermediateField.fixingSubgroup_fixedField]
  exact IntermediateField.fixedField_antitone hsub

import OMAStatements.S_mo_59448
import Mathlib

/-!
An eigenvector with nonzero eigenvalue is the image of its reciprocal rescaling.
Use this observation on the spectral theorem's orthonormal basis.
-/

open OMA.S_mo_59448 in
theorem OMA.solution : type_of% @OMA.S_mo_59448.main := by
  have aux (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →ₗ[ℝ] H)
      (hd : ∀ x, T x ∈ D) (hin : Function.Injective T)
      (ha : ∀ x, A ⟨T x, hd x⟩ = x) (e : ι → H) (μ : ι → ℝ)
      (he : Orthonormal ℝ e) (ht : ∀ i, T (e i) = μ i • e i) (i : ι) :
      μ i ≠ 0 ∧ ∃ hi : e i ∈ D, A ⟨e i, hi⟩ = (μ i)⁻¹ • e i := by
    have h : μ i ≠ 0 := by
      intro hz
      apply he.ne_zero i
      apply hin
      rw [ht, hz, zero_smul, map_zero]
    let y := (μ i)⁻¹ • e i
    have hy : T y = e i := by
      unfold y
      rw [map_smul, ht, inv_smul_smul₀ h]
    refine ⟨h, hy ▸ hd y, ?_⟩
    exact (congrArg A (Subtype.ext hy.symm)).trans (ha y)
  refine ⟨aux, ?_⟩
  intro E _ _ _ n D A T hd hn hs hin ha
  let b := hs.eigenvectorBasis hn
  refine ⟨b, fun i => (hs.eigenvalues hn i)⁻¹, fun i => ?_⟩
  exact (aux E (Fin n) D A T hd hin ha b (hs.eigenvalues hn) b.orthonormal
    (hs.apply_eigenvectorBasis hn) i).2

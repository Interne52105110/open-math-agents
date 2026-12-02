import OMAStatements.S_mo_482387
import Mathlib

/-!
(1) With `E = !![0, 1; 0, 0]` and `F = !![0, 0; 1, 0]` (both traceless), a nonzero vector of a stable
subspace produces both standard basis vectors, so the subspace is everything.
(2) The identity is not in the image: it would come from the identity matrix, whose trace is 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_482387.main := by
  refine ⟨fun W hW => ?_, fun hs => ?_⟩
  · by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    have hE : Matrix.trace !![(0 : ℂ), 1; 0, 0] = 0 := by simp [Matrix.trace_fin_two]
    have hF : Matrix.trace !![(0 : ℂ), 0; 1, 0] = 0 := by simp [Matrix.trace_fin_two]
    have hWE : ∀ v ∈ W, ![v 1, 0] ∈ W := by
      intro v hv
      have h : Matrix.mulVec !![(0 : ℂ), 1; 0, 0] v ∈ W := hW ⟨_, hE⟩ v hv
      convert h using 1
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hWF : ∀ v ∈ W, ![0, v 0] ∈ W := by
      intro v hv
      have h : Matrix.mulVec !![(0 : ℂ), 0; 1, 0] v ∈ W := hW ⟨_, hF⟩ v hv
      convert h using 1
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hb
    have hboth : ![(1 : ℂ), 0] ∈ W ∧ ![(0 : ℂ), 1] ∈ W := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv0
          funext i
          fin_cases i <;> simp [h0, h1]
        have he1 : ![(1 : ℂ), 0] ∈ W := by
          have h := W.smul_mem (v 1)⁻¹ (hWE v hv)
          convert h using 1
          funext i
          fin_cases i <;> simp [h1]
        exact ⟨he1, by simpa using hWF _ he1⟩
      · have he2 : ![(0 : ℂ), 1] ∈ W := by
          have h := W.smul_mem (v 0)⁻¹ (hWF v hv)
          convert h using 1
          funext i
          fin_cases i <;> simp [h0]
        exact ⟨by simpa using hWE _ he2, he2⟩
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • ![(1 : ℂ), 0] + x 1 • ![(0 : ℂ), 1] := by
      funext i
      fin_cases i <;> simp
    rw [hx]
    exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)
  · obtain ⟨A, hA⟩ := hs LinearMap.id
    have h1 : Matrix.toLin' A.val = Matrix.toLin' 1 := by
      rw [Matrix.toLin'_one]
      exact hA
    have hA1 : A.val = 1 := Matrix.toLin'.injective h1
    have tr : Matrix.trace A.val = 0 := A.property
    rw [hA1, Matrix.trace_one] at tr
    simp at tr

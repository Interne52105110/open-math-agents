import OMAStatements.S_arxiv_1907_04555
import Mathlib

/-!
Positive semidefiniteness of `ε - lam • 1` gives `lam * (g · g) ≤ g · ε g` pointwise, hence
`lam * G ≤ I` for the integrals. With `U ≤ C * G` we get
`lam * (U + G) ≤ lam * (1 + C) * G ≤ (1 + C) * I`.
-/

open Matrix MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04555.main := by
  intro Ω ε u g lam C hlam hC hpsd hu hg hgε hUG
  have hpt : ∀ x, lam * (g x ⬝ᵥ g x) ≤ g x ⬝ᵥ (ε *ᵥ g x) := by
    intro x
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (g x)
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    linarith
  have hint1 : lam * (∫ x in Ω, g x ⬝ᵥ g x) ≤ ∫ x in Ω, g x ⬝ᵥ (ε *ᵥ g x) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono (hg.const_mul lam) hgε (fun x => hpt x)
  have h1C : 0 < 1 + C := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h1C]
  nlinarith [mul_le_mul_of_nonneg_left hUG hlam.le, mul_le_mul_of_nonneg_right hint1 h1C.le]

import OMAStatements.S_mo_331719
import Mathlib

/-!
Both maps are polynomial; their derivatives are obtained from the derivatives of the
projections, and at the origin the quadratic term contributes 0, so the derivative is the
identity. The two maps are inverse to each other by direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  refine ⟨fun p => ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).prodMk ((hasFDerivAt_snd (𝕜 := ℂ)
      (p := p)).add ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).pow 2))).differentiableAt,
    fun p => ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).prodMk ((hasFDerivAt_snd (𝕜 := ℂ)
      (p := p)).sub ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).pow 2))).differentiableAt,
    by simp [F], by simp [φ], ?_, ?_, fun z => ⟨by simp [F, φ], by simp [F, φ]⟩⟩
  · refine (HasFDerivAt.congr_fderiv ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).add
        ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).pow 2))) ?_).fderiv
    refine ContinuousLinearMap.ext fun q => ?_
    simp
  · refine (HasFDerivAt.congr_fderiv ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).sub
        ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).pow 2))) ?_).fderiv
    refine ContinuousLinearMap.ext fun q => ?_
    simp

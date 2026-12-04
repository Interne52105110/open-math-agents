import OMAStatements.S_mo_265601
import Mathlib

/-!
Take a = 1, b = I and u x = |x|. The operator a^2 D^2 + b^2 D^2 vanishes, so the integral is zero.
Any smooth v with u = v a.e. equals u everywhere (both continuous, Lebesgue measure is open-positive),
so |x| would be differentiable at 0, which is false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265601.main := by
  refine ⟨1, Complex.I, fun x => ((|x| : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun z => ?_
    have h := Submodule.smul_mem (Submodule.span ℂ ({1, Complex.I} : Set ℂ)) z
      (Submodule.subset_span (Set.mem_insert (1 : ℂ) {Complex.I}))
    rwa [smul_eq_mul, mul_one] at h
  · exact Complex.continuous_ofReal.comp continuous_abs
  · intro φ _ _
    simp
  · rintro ⟨v, hv, huv⟩
    have hc : Continuous (fun x : ℝ => ((|x| : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_abs
    have heq := (hc.ae_eq_iff_eq MeasureTheory.volume hv.continuous).1 huv
    have hd : DifferentiableAt ℝ (fun x : ℝ => ((|x| : ℝ) : ℂ)) 0 := by
      rw [heq]
      exact (hv.differentiable (by simp)).differentiableAt
    have hr := Complex.reCLM.differentiableAt.comp (0 : ℝ) hd
    have hf : (Complex.reCLM ∘ fun x : ℝ => ((|x| : ℝ) : ℂ)) = abs := by
      funext x
      simp
    rw [hf] at hr
    exact not_differentiableAt_abs_zero hr

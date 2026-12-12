import OMAStatements.S_mo_456927
import Mathlib

/-!
It suffices to treat a vector field `v` (fix all indices but the first).  Each component is a
compactly supported `C^2` function, so it and its derivatives are integrable and the Fourier
transform turns `∂_a` into multiplication by `2 π i ξ_a`.  The div and curl equations give
`|ξ|^2 G_b(ξ) = 0` for the Fourier transforms `G_b`, so `G_b` vanishes off `0`, hence everywhere by
continuity, and Fourier inversion gives `v = 0`.
-/

open FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_456927.main := by
  intro p u hC hS hdiv hcurl
  have vec : ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ, (∀ b, ContDiff ℝ 2 (v b)) →
      (∀ b, HasCompactSupport (v b)) →
      (∀ x, ∑ a : Fin 3, OMA.S_mo_456927.pd a (v a) x = 0) →
      (∀ (k : Fin 3) x, OMA.S_mo_456927.pd (k + 1) (v (k + 2)) x
        - OMA.S_mo_456927.pd (k + 2) (v (k + 1)) x = 0) →
      ∀ b x, v b x = 0 := by
    intro v hv hvs hd hc
    have hdiff : ∀ b, Differentiable ℝ (v b) := fun b => (hv b).differentiable (by simp)
    have hfbC : ∀ b, ContDiff ℝ 2 (fun y => (v b y : ℂ)) :=
      fun b => Complex.ofRealCLM.contDiff.comp (hv b)
    have hfbS : ∀ b, HasCompactSupport (fun y => (v b y : ℂ)) :=
      fun b => (hvs b).comp_left Complex.ofReal_zero
    have hint : ∀ b, MeasureTheory.Integrable (fun y => (v b y : ℂ)) :=
      fun b => (hfbC b).continuous.integrable_of_hasCompactSupport (hfbS b)
    have hintd : ∀ b, MeasureTheory.Integrable (fderiv ℝ (fun y => (v b y : ℂ))) :=
      fun b => ((hfbC b).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
        ((hfbS b).fderiv (𝕜 := ℝ))
    have hofd : ∀ b x, fderiv ℝ (fun y => (v b y : ℂ)) x =
        Complex.ofRealCLM.comp (fderiv ℝ (v b) x) := by
      intro b x
      exact (Complex.ofRealCLM.hasFDerivAt.comp x ((hdiff b) x).hasFDerivAt).fderiv
    have hpdint : ∀ a b, MeasureTheory.Integrable
        (fun x => ((OMA.S_mo_456927.pd a (v b) x : ℝ) : ℂ)) := by
      intro a b
      apply Continuous.integrable_of_hasCompactSupport
      · exact Complex.continuous_ofReal.comp
          (((hv b).continuous_fderiv (by simp)).clm_apply continuous_const)
      · exact ((hvs b).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single a 1)).comp_left
          Complex.ofReal_zero
    have hD : ∀ a b ξ, 𝓕 (fun x => ((OMA.S_mo_456927.pd a (v b) x : ℝ) : ℂ)) ξ =
        2 * (Real.pi : ℂ) * Complex.I * (ξ a : ℂ) * 𝓕 (fun y => (v b y : ℂ)) ξ := by
      intro a b ξ
      have h1 := congrFun (Real.fourier_fderiv (hint b) ((hfbC b).differentiable (by simp))
        (hintd b)) ξ
      have h2 := congrArg (fun L => L (EuclideanSpace.single a (1 : ℝ))) h1
      rw [Real.fourier_continuousLinearMap_apply (hintd b),
        VectorFourier.fourierSMulRight_apply] at h2
      have h3 : (fun x => fderiv ℝ (fun y => (v b y : ℂ)) x (EuclideanSpace.single a 1)) =
          (fun x => ((OMA.S_mo_456927.pd a (v b) x : ℝ) : ℂ)) := by
        funext x
        rw [hofd]
        rfl
      rw [h3] at h2
      rw [h2]
      have hin : ((innerSL ℝ) ξ) (EuclideanSpace.single a 1) = ξ a := by
        rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
        simp
      simp [Complex.real_smul]
      rw [hin]
      ring
    have hG0 : ∀ b ξ, ξ ≠ 0 → 𝓕 (fun y => (v b y : ℂ)) ξ = 0 := by
      intro b ξ hξ
      have hz : ∀ x, ∑ a : Fin 3, ((OMA.S_mo_456927.pd a (v a) x : ℝ) : ℂ) = 0 := by
        intro x
        exact_mod_cast hd x
      have hdivF : ∑ a : Fin 3, 𝓕 (fun x => ((OMA.S_mo_456927.pd a (v a) x : ℝ) : ℂ)) ξ = 0 := by
        simp only [Real.fourier_eq]
        rw [← MeasureTheory.integral_finsetSum]
        · simp only [← Finset.smul_sum, hz, smul_zero, MeasureTheory.integral_zero]
        · intro a _
          exact (Real.fourierIntegral_convergent_iff ξ).2 (hpdint a a)
      have e0 : ∀ x, OMA.S_mo_456927.pd 1 (v 2) x = OMA.S_mo_456927.pd 2 (v 1) x :=
        fun x => sub_eq_zero.1 (hc 0 x)
      have e1 : ∀ x, OMA.S_mo_456927.pd 2 (v 0) x = OMA.S_mo_456927.pd 0 (v 2) x :=
        fun x => sub_eq_zero.1 (hc 1 x)
      have e2 : ∀ x, OMA.S_mo_456927.pd 0 (v 1) x = OMA.S_mo_456927.pd 1 (v 0) x :=
        fun x => sub_eq_zero.1 (hc 2 x)
      have F0 : 𝓕 (fun x => ((OMA.S_mo_456927.pd 1 (v 2) x : ℝ) : ℂ)) ξ =
          𝓕 (fun x => ((OMA.S_mo_456927.pd 2 (v 1) x : ℝ) : ℂ)) ξ := by simp only [e0]
      have F1 : 𝓕 (fun x => ((OMA.S_mo_456927.pd 2 (v 0) x : ℝ) : ℂ)) ξ =
          𝓕 (fun x => ((OMA.S_mo_456927.pd 0 (v 2) x : ℝ) : ℂ)) ξ := by simp only [e1]
      have F2 : 𝓕 (fun x => ((OMA.S_mo_456927.pd 0 (v 1) x : ℝ) : ℂ)) ξ =
          𝓕 (fun x => ((OMA.S_mo_456927.pd 1 (v 0) x : ℝ) : ℂ)) ξ := by simp only [e2]
      rw [hD, hD] at F0 F1 F2
      rw [Fin.sum_univ_three, hD, hD, hD] at hdivF
      have hpos : (0 : ℝ) < ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
        have h1 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
        have h2 : ‖ξ‖ ^ 2 = ∑ i, (ξ i) ^ 2 := EuclideanSpace.real_norm_sq_eq ξ
        rw [Fin.sum_univ_three] at h2
        nlinarith
      have hK : 2 * (Real.pi : ℂ) * Complex.I *
          ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) ?_
        exact_mod_cast hpos.ne'
      have P : ∀ c : Fin 3, 𝓕 (fun y => (v c y : ℂ)) ξ * (2 * (Real.pi : ℂ) * Complex.I *
          ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2)) = 0 →
          𝓕 (fun y => (v c y : ℂ)) ξ = 0 := fun c hc => (mul_eq_zero.1 hc).resolve_right hK
      have P0 : 𝓕 (fun y => (v 0 y : ℂ)) ξ = 0 := P 0 (by
        linear_combination (ξ 0 : ℂ) * hdivF - (ξ 1 : ℂ) * F2 + (ξ 2 : ℂ) * F1)
      have P1 : 𝓕 (fun y => (v 1 y : ℂ)) ξ = 0 := P 1 (by
        linear_combination (ξ 1 : ℂ) * hdivF - (ξ 2 : ℂ) * F0 + (ξ 0 : ℂ) * F2)
      have P2 : 𝓕 (fun y => (v 2 y : ℂ)) ξ = 0 := P 2 (by
        linear_combination (ξ 2 : ℂ) * hdivF - (ξ 0 : ℂ) * F1 + (ξ 1 : ℂ) * F0)
      fin_cases b
      · exact P0
      · exact P1
      · exact P2
    have hG : ∀ b, 𝓕 (fun y => (v b y : ℂ)) = 0 := by
      intro b
      have hcont : Continuous (𝓕 (fun y => (v b y : ℂ))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (hint b)
      exact hcont.ext_on (dense_compl_singleton 0) continuous_zero (fun ξ hξ => hG0 b ξ hξ)
    intro b x
    have hinv := congrFun (Continuous.fourierInv_fourier_eq (hfbC b).continuous (hint b)
      (by rw [hG b]; exact MeasureTheory.integrable_zero _ _ _)) x
    rw [hG b, Real.fourierInv_eq] at hinv
    simp only [Pi.zero_apply, smul_zero, MeasureTheory.integral_zero] at hinv
    exact_mod_cast hinv.symm
  intro I x
  have hcurl' : ∀ (k : Fin 3) y,
      OMA.S_mo_456927.pd (k + 1) (u (Fin.cons (k + 2) (Fin.tail I))) y
        - OMA.S_mo_456927.pd (k + 2) (u (Fin.cons (k + 1) (Fin.tail I))) y = 0 := by
    intro k y
    have h := hcurl (Fin.cons k (Fin.tail I)) y
    simp only [Fin.cons_zero, Fin.update_cons_zero] at h
    exact h
  have := vec (fun a => u (Fin.cons a (Fin.tail I))) (fun _ => hC _) (fun _ => hS _)
    (fun y => hdiv (Fin.tail I) y) hcurl' (I 0) x
  simp only [Fin.cons_self_tail] at this
  exact this

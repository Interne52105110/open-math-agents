import OMAStatements.S_mo_122273
import Mathlib

/-!
Write the triangle as the image of the standard simplex `S = {(s, t) | s, t ≥ 0, s + t ≤ 1}`
under the linear map `L (s, t) = s • P₁ + t • P₂`, whose determinant is `P₁ × P₂`.
If the determinant vanishes the triangle is a null set and both sides are `0`. Otherwise `L` is
injective and the change of variables formula reduces the integral to `|P₁ × P₂|` times the
integral over `S` of a quadratic form, computed by Fubini and the fundamental theorem of calculus
(`∫_S s² = ∫_S t² = 1/12`, `∫_S s t = 1/24`).
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  obtain ⟨S, hSdef⟩ : ∃ S : Set (ℝ × ℝ), S = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
    ⟨_, rfl⟩
  have hSc : IsCompact S := by
    rw [hSdef]
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0:ℝ), (0:ℝ))) (b := ((1:ℝ), (1:ℝ))))
      ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro p ⟨h1, h2, h3⟩
      exact ⟨Prod.le_def.2 ⟨h1, h2⟩,
        Prod.le_def.2 ⟨(by linarith : p.1 ≤ 1), (by linarith : p.2 ≤ 1)⟩⟩
  have hI : ∀ (u k0 k1 k2 k3 : ℝ), ∫ y in (0:ℝ)..u, (k0 + k1 * y + k2 * y ^ 2 + k3 * y ^ 3) =
      k0 * u + k1 * u ^ 2 / 2 + k2 * u ^ 3 / 3 + k3 * u ^ 4 / 4 := by
    intro u k0 k1 k2 k3
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) u, HasDerivAt
        (fun y : ℝ => k0 * y + k1 * y ^ 2 / 2 + k2 * y ^ 3 / 3 + k3 * y ^ 4 / 4)
        (k0 + k1 * x + k2 * x ^ 2 + k3 * x ^ 3) x := by
      intro x _
      have h := ((((hasDerivAt_id' x).const_mul k0).add
        (((hasDerivAt_pow 2 x).const_mul k1).div_const 2)).add
        (((hasDerivAt_pow 3 x).const_mul k2).div_const 3)).add
        (((hasDerivAt_pow 4 x).const_mul k3).div_const 4)
      exact h.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y : ℝ => k0 + k1 * y + k2 * y ^ 2 + k3 * y ^ 3).intervalIntegrable
        0 u)]
    ring
  have key : ∀ a b c : ℝ,
      ∫ x in S, (a * x.1 ^ 2 + b * (x.1 * x.2) + c * x.2 ^ 2) = a / 12 + b / 24 + c / 12 := by
    intro a b c
    have hcont : Continuous (fun x : ℝ × ℝ => a * x.1 ^ 2 + b * (x.1 * x.2) + c * x.2 ^ 2) := by
      fun_prop
    have hint : Integrable
        (S.indicator (fun x : ℝ × ℝ => a * x.1 ^ 2 + b * (x.1 * x.2) + c * x.2 ^ 2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (hcont.continuousOn.integrableOn_compact hSc).integrable_indicator hSc.measurableSet
    rw [← integral_indicator hSc.measurableSet, Measure.volume_eq_prod, integral_prod _ hint]
    have inner : ∀ s : ℝ,
        ∫ t, S.indicator (fun x : ℝ × ℝ => a * x.1 ^ 2 + b * (x.1 * x.2) + c * x.2 ^ 2) (s, t) =
          (Set.Icc (0:ℝ) 1).indicator
            (fun s => a * s ^ 2 * (1 - s) + b * s * (1 - s) ^ 2 / 2 + c * (1 - s) ^ 3 / 3) s := by
      intro s
      by_cases hs : s ∈ Set.Icc (0:ℝ) 1
      · have e : (fun t => S.indicator
            (fun x : ℝ × ℝ => a * x.1 ^ 2 + b * (x.1 * x.2) + c * x.2 ^ 2) (s, t)) =
            (Set.Icc 0 (1 - s)).indicator (fun t => a * s ^ 2 + b * s * t + c * t ^ 2 + 0 * t ^ 3) := by
          funext t
          by_cases ht : t ∈ Set.Icc 0 (1 - s)
          · have hm : (s, t) ∈ S := by
              rw [hSdef]
              exact ⟨hs.1, ht.1, by linarith [ht.2]⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
            dsimp only
            ring
          · have hm : (s, t) ∉ S := by
              rw [hSdef]
              rintro ⟨_, h2, h3⟩
              exact ht ⟨h2, by linarith⟩
            rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
        rw [Set.indicator_of_mem hs, e, integral_indicator measurableSet_Icc,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hs.2]), hI]
        ring
      · have e : (fun t => S.indicator
            (fun x : ℝ × ℝ => a * x.1 ^ 2 + b * (x.1 * x.2) + c * x.2 ^ 2) (s, t)) =
            fun _ => (0:ℝ) := by
          funext t
          have hm : (s, t) ∉ S := by
            rw [hSdef]
            rintro ⟨h1, _, h3⟩
            exact hs ⟨h1, by linarith⟩
          rw [Set.indicator_of_notMem hm]
        rw [Set.indicator_of_notMem hs, e, integral_zero]
    simp only [inner]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have e2 : (fun s : ℝ => a * s ^ 2 * (1 - s) + b * s * (1 - s) ^ 2 / 2 + c * (1 - s) ^ 3 / 3) =
        fun s => c / 3 + (b / 2 - c) * s + (a - b + c) * s ^ 2 + (-a + b / 2 - c / 3) * s ^ 3 := by
      funext s
      ring
    rw [e2, hI]
    ring
  obtain ⟨Lc, hL, hdet⟩ : ∃ Lc : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      (∀ x : ℝ × ℝ, Lc x = (P₁.1 * x.1 + P₂.1 * x.2, P₁.2 * x.1 + P₂.2 * x.2)) ∧
      Lc.det = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
    refine ⟨LinearMap.toContinuousLinearMap
      (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        !![P₁.1, P₂.1; P₁.2, P₂.2]), fun x => ?_, ?_⟩
    · exact Matrix.toLin_finTwoProd_apply _ _ _ _ x
    · rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
      ring
  have hT : OMA.S_mo_122273.triangle P₁ P₂ = Lc '' S := by
    ext x
    simp only [OMA.S_mo_122273.triangle, hSdef, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨(s, t), ⟨hs, ht, hst⟩, ?_⟩
      rw [hL]
      ext <;> simp <;> ring
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨p.1, p.2, h1, h2, h3, ?_⟩
      rw [hL]
      ext <;> simp <;> ring
  rw [hT]
  rcases eq_or_ne (P₁.1 * P₂.2 - P₁.2 * P₂.1) 0 with hD | hD
  · have hnull : volume (Lc '' S) = 0 := by
      rw [Measure.addHaar_image_continuousLinearMap,
        show LinearMap.det (Lc : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0 from hdet.trans hD]
      simp
    rw [setIntegral_measure_zero _ hnull, hD, abs_zero, zero_div, zero_mul]
  · have hinj : Set.InjOn Lc S := by
      intro x _ y _ h
      rw [hL, hL] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := h
      ext
      · exact mul_left_cancel₀ hD (by linear_combination P₂.2 * e1 - P₂.1 * e2)
      · exact mul_left_cancel₀ hD (by linear_combination P₁.1 * e2 - P₁.2 * e1)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hSc.measurableSet
      (fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt) hinj]
    have hpt : ∀ x : ℝ × ℝ, |Lc.det| • ((Lc x).1 ^ 2 + (Lc x).2 ^ 2) =
        |P₁.1 * P₂.2 - P₁.2 * P₂.1| * ((P₁.1 ^ 2 + P₁.2 ^ 2) * x.1 ^ 2 +
          (2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2)) * (x.1 * x.2) + (P₂.1 ^ 2 + P₂.2 ^ 2) * x.2 ^ 2) := by
      intro x
      simp only [hL, hdet, smul_eq_mul]
      ring
    simp only [hpt]
    rw [integral_const_mul, key]
    ring

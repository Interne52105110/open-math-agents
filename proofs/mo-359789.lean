import OMAStatements.S_mo_359789
import Mathlib

/-!
Evaluate the sine integral directly. The two coordinates are homogeneous
of degree zero, but the second has opposite limits along the two axes.
-/

open OMA.S_mo_359789 Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_359789.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (∫ _ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, -Real.sin θ) = -(4*π) := by
      rw [intervalIntegral.integral_neg, integral_sin, intervalIntegral.integral_const]
      simp
      ring
    exact ⟨h, h.trans_ne (by exact neg_ne_zero.mpr (by positivity))⟩
  · rintro ⟨x,y⟩ h
    have hd : 0 < ‖x‖^2 + ‖y‖^2 := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun e => h (Prod.ext hx e)
        positivity
      · positivity
    constructor
    · dsimp [hopfMap]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_conj,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      field_simp
      ring
    · intro l hl
      have hp : 0 < ‖l‖^2 := by positivity
      apply Prod.ext
      · dsimp [hopfMap]
        rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, Complex.ofReal_mul,
          map_mul]
        have he : (↑(‖l‖^2) : ℂ) = l * starRingEnd ℂ l := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [he, show 2 * (l * x) * (starRingEnd ℂ l * starRingEnd ℂ y) =
          (l * starRingEnd ℂ l) * (2 * x * starRingEnd ℂ y) by ring]
        exact mul_div_mul_left _ _ (mul_ne_zero hl ((map_ne_zero (starRingEnd ℂ)).mpr hl))
      · dsimp [hopfMap]
        simp only [norm_mul, mul_pow, ← mul_sub, ← mul_add]
        exact mul_div_mul_left _ _ hp.ne'
  · rintro ⟨H,hH,h⟩
    have lim (p : ℂ → ℂ × ℂ) (hp : Continuous p) (hz : p 0 = 0) (v : ℝ)
        (hv : ∀ t, t ≠ 0 → (H (p t)).2 = v) : (H 0).2 = v := by
      have e : Continuous (fun t => (H (p t)).2) := (hH.comp hp).snd
      have he := tendsto_nhds_unique (e.continuousAt.continuousWithinAt
        (x := 0) (s := {0}ᶜ)) (tendsto_const_nhds.congr'
          (show (fun _ : ℂ => v) =ᶠ[𝓝[≠] 0] (fun t => (H (p t)).2) from
            eventually_mem_nhdsWithin.mono fun t ht => (hv t ht).symm))
      change (H (p 0)).2 = v at he
      rw [hz] at he
      exact he
    have a := lim (fun t => (t,0)) (by fun_prop) rfl 1 (by
      intro t ht
      rw [h _ (fun e => ht (congrArg Prod.fst e))]
      simp [hopfMap, ht])
    have b := lim (fun t => (0,t)) (by fun_prop) rfl (-1) (by
      intro t ht
      rw [h _ (fun e => ht (congrArg Prod.snd e))]
      simp [hopfMap, ht])
    linarith

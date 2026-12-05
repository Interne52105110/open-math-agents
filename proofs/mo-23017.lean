import OMAStatements.S_mo_23017
import Mathlib

/-!
(1) A parallel circle at height 1/2 on the spheroid x^2 + y^2 + 3 z^2 = 1 is a curvature line
but not a geodesic. (2) The helix (cos t, sin t, t) on the cylinder x^2 + y^2 = 1 is a geodesic
but nowhere a curvature line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23017.main := by
  have hd1 : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => (![(1/2) * Real.cos x, (1/2) * Real.sin x, 1/2] : Fin 3 → ℝ))
      ![-(1/2) * Real.sin t, (1/2) * Real.cos t, 0] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · show HasDerivAt (fun x : ℝ => (1/2) * Real.cos x) (-(1/2) * Real.sin t) t
      exact ((Real.hasDerivAt_cos t).const_mul (1/2)).congr_deriv (by ring)
    · show HasDerivAt (fun x : ℝ => (1/2) * Real.sin x) ((1/2) * Real.cos t) t
      exact (Real.hasDerivAt_sin t).const_mul (1/2)
    · show HasDerivAt (fun _ : ℝ => (1/2 : ℝ)) 0 t
      exact hasDerivAt_const t _
  have hd2 : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => (![-(1/2) * Real.sin x, (1/2) * Real.cos x, 0] : Fin 3 → ℝ))
      ![-(1/2) * Real.cos t, -(1/2) * Real.sin t, 0] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · show HasDerivAt (fun x : ℝ => -(1/2) * Real.sin x) (-(1/2) * Real.cos t) t
      exact (Real.hasDerivAt_sin t).const_mul (-(1/2))
    · show HasDerivAt (fun x : ℝ => (1/2) * Real.cos x) (-(1/2) * Real.sin t) t
      exact ((Real.hasDerivAt_cos t).const_mul (1/2)).congr_deriv (by ring)
    · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
      exact hasDerivAt_const t _
  have hd3 : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => (![Real.cos x, Real.sin x, x] : Fin 3 → ℝ))
      ![-Real.sin t, Real.cos t, 1] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · show HasDerivAt (fun x : ℝ => Real.cos x) (-Real.sin t) t
      exact Real.hasDerivAt_cos t
    · show HasDerivAt (fun x : ℝ => Real.sin x) (Real.cos t) t
      exact Real.hasDerivAt_sin t
    · show HasDerivAt (fun x : ℝ => x) 1 t
      exact hasDerivAt_id t
  have hd4 : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => (![-Real.sin x, Real.cos x, 1] : Fin 3 → ℝ))
      ![-Real.cos t, -Real.sin t, 0] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · show HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos t) t
      exact (Real.hasDerivAt_sin t).neg
    · show HasDerivAt (fun x : ℝ => Real.cos x) (-Real.sin t) t
      exact Real.hasDerivAt_cos t
    · show HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t
      exact hasDerivAt_const t _
  have hD1 : deriv (fun x : ℝ => (![(1/2) * Real.cos x, (1/2) * Real.sin x, 1/2] : Fin 3 → ℝ))
      = fun t => ![-(1/2) * Real.sin t, (1/2) * Real.cos t, 0] := by
    funext t
    exact (hd1 t).deriv
  have hD2 : deriv (fun x : ℝ => (![-(1/2) * Real.sin x, (1/2) * Real.cos x, 0] : Fin 3 → ℝ))
      = fun t => ![-(1/2) * Real.cos t, -(1/2) * Real.sin t, 0] := by
    funext t
    exact (hd2 t).deriv
  have hD3 : deriv (fun x : ℝ => (![Real.cos x, Real.sin x, x] : Fin 3 → ℝ))
      = fun t => ![-Real.sin t, Real.cos t, 1] := by
    funext t
    exact (hd3 t).deriv
  have hD4 : deriv (fun x : ℝ => (![-Real.sin x, Real.cos x, 1] : Fin 3 → ℝ))
      = fun t => ![-Real.cos t, -Real.sin t, 0] := by
    funext t
    exact (hd4 t).deriv
  refine ⟨⟨1, 3, fun x : ℝ => (![(1/2) * Real.cos x, (1/2) * Real.sin x, 1/2] : Fin 3 → ℝ),
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun x : ℝ => (![Real.cos x, Real.sin x, x] : Fin 3 → ℝ), ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ 2 (fun x : ℝ => (1/2) * Real.cos x)
      exact contDiff_const.mul Real.contDiff_cos
    · show ContDiff ℝ 2 (fun x : ℝ => (1/2) * Real.sin x)
      exact contDiff_const.mul Real.contDiff_sin
    · show ContDiff ℝ 2 (fun _ : ℝ => (1/2 : ℝ))
      exact contDiff_const
  · intro t
    show 1 * ((1/2) * Real.cos t) ^ 2 + 1 * ((1/2) * Real.sin t) ^ 2 + 3 * (1/2) ^ 2 = 1
    linear_combination (1/4) * Real.sin_sq_add_cos_sq t
  · intro t h
    rw [hD1] at h
    have h0 : -(1/2) * Real.sin t = 0 := congrFun h 0
    have h1 : (1/2) * Real.cos t = 0 := congrFun h 1
    nlinarith [Real.sin_sq_add_cos_sq t]
  · intro t
    refine ⟨1, 0, ?_⟩
    rw [hD1]
    funext i
    fin_cases i
    · show 1 * (-(1/2) * Real.sin t) = 1 * (-(1/2) * Real.sin t)
        + 0 * (1 * ((1/2) * Real.cos t))
      ring
    · show 1 * ((1/2) * Real.cos t) = 1 * ((1/2) * Real.cos t)
        + 0 * (1 * ((1/2) * Real.sin t))
      ring
    · show 3 * (0 : ℝ) = 1 * 0 + 0 * (3 * (1/2))
      ring
  · intro h
    obtain ⟨k, l, hkl⟩ := h 0
    rw [hD1, hD2] at hkl
    have h0 : -(1/2) * Real.cos 0 = k * (-(1/2) * Real.sin 0) + l * (1 * ((1/2) * Real.cos 0)) :=
      congrFun hkl 0
    have h2 : (0 : ℝ) = k * 0 + l * (3 * (1/2)) := congrFun hkl 2
    rw [Real.cos_zero, Real.sin_zero] at h0
    linarith
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ 2 (fun x : ℝ => Real.cos x)
      exact Real.contDiff_cos
    · show ContDiff ℝ 2 (fun x : ℝ => Real.sin x)
      exact Real.contDiff_sin
    · show ContDiff ℝ 2 (fun x : ℝ => x)
      exact contDiff_id
  · intro t
    show 1 * Real.cos t ^ 2 + 1 * Real.sin t ^ 2 + 0 * t ^ 2 = 1
    linear_combination Real.sin_sq_add_cos_sq t
  · intro t h
    rw [hD3] at h
    have h2 : (1 : ℝ) = 0 := congrFun h 2
    exact one_ne_zero h2
  · intro t
    refine ⟨0, -1, ?_⟩
    rw [hD3, hD4]
    funext i
    fin_cases i
    · show -Real.cos t = 0 * -Real.sin t + -1 * (1 * Real.cos t)
      ring
    · show -Real.sin t = 0 * Real.cos t + -1 * (1 * Real.sin t)
      ring
    · show (0 : ℝ) = 0 * 1 + -1 * (0 * t)
      ring
  · rintro t ⟨k, l, h⟩
    rw [hD3] at h
    have h0 : 1 * -Real.sin t = k * -Real.sin t + l * (1 * Real.cos t) := congrFun h 0
    have h1 : 1 * Real.cos t = k * Real.cos t + l * (1 * Real.sin t) := congrFun h 1
    have h2 : 0 * (1 : ℝ) = k * 1 + l * (0 * t) := congrFun h 2
    have hk : k = 0 := by linarith
    subst hk
    have hs : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
      linear_combination (-Real.sin t) * h0 + Real.cos t * h1
    linarith [Real.sin_sq_add_cos_sq t]

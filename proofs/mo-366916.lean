import OMAStatements.S_mo_366916
import Mathlib

/-!
Compare the quadratic algebra coordinates. Restrict a putative product
to lines and take the limit after dividing by the square of the parameter.
The resulting product of linear forms cannot equal the quadratic part.
-/

open OMA.S_mo_366916 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_366916.main := by
  refine ⟨?_, ?_, by simp [chartProjection], ?_, ?_⟩
  · intro x h
    have a := h ![0, 1, 0]
    have b := h ![1, 0, 0]
    have c := h ![0, 0, 1]
    simp [lefschetzQuadratic] at a b c
    ext i
    fin_cases i <;> simp
    · linear_combination a
    · linear_combination b
    · linear_combination c / 2
  · intro R _ p b t
    simp [chartLiesInFiber, QuadraticAlgebra.ext_iff, pow_two, chartProjection]
    constructor
    · rintro ⟨ht, hb⟩
      constructor
      · linear_combination hb
      · linear_combination -ht
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · have d (i : Fin 5) := hasFDerivAt_apply (𝕜 := ℂ) i (0 : Fin 5 → ℂ)
    have h := ((d 3).mul (d 3)).add (((d 2).add ((d 4).mul (d 4))).mul (d 0))
    convert! h using 1
    · funext x
      simp [chartProjection, pow_two]
    · ext x
      simp
  · rintro ⟨g, h, g0, h0, dg, dh, he⟩
    let G := fderiv ℂ g 0
    let H := fderiv ℂ h 0
    have quad (v : Fin 5 → ℂ) (hv : v 4 = 0) :
        G v * H v = (v 3)^2 + v 2 * v 0 := by
      have lim := ((dg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero).mul
        ((dh.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero)
      apply tendsto_nhds_unique lim
      have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℂ => t • v) 0 := by fun_prop
        have hl : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 ((0 : ℂ) • v)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_smul] at hl
        exact hl
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t eq hn
      change t ≠ 0 at hn
      simp only [zero_add, g0, h0, sub_zero, smul_eq_mul]
      rw [mul_mul_mul_comm, ← eq]
      simp [chartProjection, hv]
      field_simp
    let u : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
    let v : Fin 5 → ℂ := ![0, 0, 1, 0, 0]
    let w : Fin 5 → ℂ := ![0, 0, 0, 1, 0]
    have a := quad u rfl
    have b := quad v rfl
    have c := quad w rfl
    have d := quad (u + w) (by simp [u, w])
    have e := quad (u + v) (by simp [u, v])
    simp only [map_add, Pi.add_apply] at d e
    change G u * H u = (0 : ℂ)^2 + 0 * 1 at a
    change G v * H v = (0 : ℂ)^2 + 1 * 0 at b
    change G w * H w = (1 : ℂ)^2 + 0 * 0 at c
    change (G u + G w) * (H u + H w) = ((0 : ℂ)+1)^2 + (0+0)*(1+0) at d
    change (G u + G v) * (H u + H v) = ((0 : ℂ)+0)^2 + (0+1)*(1+0) at e
    norm_num at a b c d e
    have gw : G w ≠ 0 := left_ne_zero_of_mul_eq_one c
    have hw : H w ≠ 0 := right_ne_zero_of_mul_eq_one c
    have hu : G u = 0 ∧ H u = 0 := by
      rcases a with ha | ha
      · refine ⟨ha, (mul_eq_zero.mp (show G w * H u = 0 by
          rw [ha] at d
          linear_combination d - c)).resolve_left gw⟩
      · refine ⟨(mul_eq_zero.mp (show G u * H w = 0 by
          rw [ha] at d
          linear_combination d - c)).resolve_right hw, ha⟩
    simp [hu.1, hu.2] at e
    exact (one_ne_zero ((e.symm).trans (mul_eq_zero.mpr b)))

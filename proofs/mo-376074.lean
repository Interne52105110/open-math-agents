import OMAStatements.S_mo_376074
import Mathlib

/-!
Substituting y = t s gives the integral from 0 to t as t times A, where A is the integral of
exp (-t^2 s^2) over [0,1]. The push-forward integral equals the integral over the unit cube of
exp (-t^2 |x|^2), which factors as a product, so it equals A ^ n.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_376074.main := by
  intro n hn t
  dsimp only
  have hA : ∫ y in (0:ℝ)..t, Real.exp (-y^2) = t * ∫ s in (0:ℝ)..1, Real.exp (-t^2 * s^2) := by
    have h := intervalIntegral.smul_integral_comp_mul_left
      (f := fun y : ℝ => Real.exp (-y^2)) (a := 0) (b := 1) t
    simp only [mul_zero, mul_one, smul_eq_mul, mul_pow] at h
    rw [← h]
    simp only [neg_mul]
  have hA0 : 0 ≤ ∫ s in (0:ℝ)..1, Real.exp (-t^2 * s^2) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => (Real.exp_pos _).le
  have hRc : Continuous (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2)) := by fun_prop
  have hsub : Set.pi Set.univ (fun _ : Fin n => Icc (0:ℝ) 1) ⊆
      (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2)) ⁻¹' Icc 0 (Real.sqrt n) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Icc]
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
    calc ∑ i, (x i)^2 ≤ ∑ _i : Fin n, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (hx i (Set.mem_univ i)).1 (hx i (Set.mem_univ i)).2
      _ = n := by simp
  have hf : ∀ x : Fin n → ℝ, Real.exp (-t^2 * (Real.sqrt (∑ i, (x i)^2))^2)
      = ∏ i, Real.exp (-t^2 * (x i)^2) := fun x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.mul_sum, Real.exp_sum]
  have hI : ∫ r in Icc 0 (Real.sqrt n), Real.exp (-t^2 * r^2) ∂(Measure.map
      (fun x : Fin n → ℝ => Real.sqrt (∑ i, (x i)^2))
      (volume.restrict (Set.pi Set.univ (fun _ : Fin n => Icc (0:ℝ) 1))))
      = (∫ s in (0:ℝ)..1, Real.exp (-t^2 * s^2)) ^ n := by
    rw [setIntegral_map measurableSet_Icc
      (by fun_prop : Continuous fun r : ℝ => Real.exp (-t^2 * r^2)).aestronglyMeasurable
      hRc.aemeasurable, Measure.restrict_restrict (hRc.measurable measurableSet_Icc),
      Set.inter_eq_self_of_subset_right hsub]
    simp only [hf]
    rw [volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_pow (fun s : ℝ => Real.exp (-t^2 * s^2)), Fintype.card_fin,
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  refine ⟨?_, ?_⟩
  · rw [hA, hI, mul_pow]
  · rw [hA, hI]
    congr 1
    show _ = ((∫ s in (0:ℝ)..1, Real.exp (-t^2 * s^2)) ^ n) ^ (1 / (n:ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast hA0 hn.ne']

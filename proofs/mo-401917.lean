import OMAStatements.S_mo_401917
import Mathlib

/-!
Write T as the sum of its coordinates times the basis vectors Pi.single i 1. Each coordinate
satisfies |T i| / scale i ≤ metricNorm (one term of a sum of squares), so the coordinate bounds
add up to the metric bound with constant ∑ C i. Conversely, metricNorm (Pi.single i 1) = 1 / scale i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401917.main := by
  intro n a M φ Φ _ hM hφ hΦ
  have hs : ∀ X i, 0 < OMA.S_mo_401917.scale φ Φ X i := by
    intro X i
    rcases i with i | i
    · exact hφ X
    · exact hΦ X
  constructor
  · intro h
    choose C hC0 hC using h
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC0 i), fun X T => ?_⟩
    have hT : T = ∑ i, T i • (Pi.single i (1 : ℝ) : OMA.S_mo_401917.Phase n) := by
      ext j
      simp [Pi.single_apply]
    have hLT : fderiv ℝ a X T = ∑ i, T i • fderiv ℝ a X (Pi.single i 1) := by
      conv_lhs => rw [hT]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_smul (fderiv ℝ a X) _ _)
    have hle : ∀ i, |T i| / OMA.S_mo_401917.scale φ Φ X i ≤ OMA.S_mo_401917.metricNorm φ Φ X T := by
      intro i
      have h1 := Real.abs_le_sqrt (Finset.single_le_sum
        (f := fun j => (T j / OMA.S_mo_401917.scale φ Φ X j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      rw [abs_div, abs_of_pos (hs X i)] at h1
      exact h1
    calc ‖fderiv ℝ a X T‖ = ‖∑ i, T i • fderiv ℝ a X (Pi.single i 1)‖ := by rw [hLT]
      _ ≤ ∑ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i, |T i| * ‖fderiv ℝ a X (Pi.single i 1)‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, |T i| * (C i * M X / OMA.S_mo_401917.scale φ Φ X i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hC i X) (abs_nonneg _))
      _ ≤ ∑ i, C i * M X * OMA.S_mo_401917.metricNorm φ Φ X T := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have e : |T i| * (C i * M X / OMA.S_mo_401917.scale φ Φ X i)
              = C i * M X * (|T i| / OMA.S_mo_401917.scale φ Φ X i) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (hle i) (mul_nonneg (hC0 i) (hM X).le)
      _ = (∑ i, C i) * M X * OMA.S_mo_401917.metricNorm φ Φ X T := by
          rw [Finset.sum_mul, Finset.sum_mul]
  · rintro ⟨C, hC0, hC⟩ i
    refine ⟨C, hC0, fun X => ?_⟩
    have hm : OMA.S_mo_401917.metricNorm φ Φ X (Pi.single i 1)
        = 1 / OMA.S_mo_401917.scale φ Φ X i := by
      unfold OMA.S_mo_401917.metricNorm
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same,
        Real.sqrt_sq (div_pos one_pos (hs X i)).le]
    calc ‖fderiv ℝ a X (Pi.single i 1)‖
        ≤ C * M X * OMA.S_mo_401917.metricNorm φ Φ X (Pi.single i 1) := hC X _
      _ = C * M X / OMA.S_mo_401917.scale φ Φ X i := by rw [hm, mul_one_div]

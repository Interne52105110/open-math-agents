import OMAStatements.S_mo_308040
import Mathlib

/-!
Bound the kernel by the constant C * t ^ (-n/2) (the Gaussian factor is at most 1), integrate
against μ to get 1 ≤ C * t ^ (-n/2) * area n, hence t ^ (n/2) ≤ C * area n for t < T, and let
t tend to T from the left.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308040.main := by
  intro n T hT μ _ hμ p C hC hint hbound
  have harea : 0 < OMA.S_mo_308040.area n := by
    unfold OMA.S_mo_308040.area
    have h1 : 0 < (n + 1 : ℝ) / 2 := by positivity
    have h2 := Real.Gamma_pos_of_pos h1
    have h3 : 0 < Real.pi ^ ((n + 1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    exact div_pos (mul_pos two_pos h3) h2
  let x₀ : OMA.S_mo_308040.RoundSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have key : ∀ t ∈ Set.Ioo 0 T, t ^ ((n : ℝ) / 2) ≤ C * OMA.S_mo_308040.area n := by
    intro t ht
    have htp : 0 < t := ht.1
    obtain ⟨hi, h1⟩ := hint t ht x₀
    have hb : ∀ y, p t x₀ y ≤ C * t ^ (-(n : ℝ) / 2) := by
      intro y
      refine (hbound t ht x₀ y).trans ?_
      apply mul_le_of_le_one_right (mul_nonneg hC (Real.rpow_nonneg htp.le _))
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact neg_nonpos.mpr (sq_nonneg _)
      · positivity
    have hle : (1 : ℝ) ≤ C * t ^ (-(n : ℝ) / 2) * OMA.S_mo_308040.area n := by
      rw [← h1]
      calc ∫ y, p t x₀ y ∂μ ≤ ∫ _y, C * t ^ (-(n : ℝ) / 2) ∂μ :=
            MeasureTheory.integral_mono hi (MeasureTheory.integrable_const _) hb
        _ = C * t ^ (-(n : ℝ) / 2) * OMA.S_mo_308040.area n := by
            rw [MeasureTheory.integral_const, hμ, smul_eq_mul, mul_comm]
    have hmul : t ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add htp, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have htn : 0 ≤ t ^ ((n : ℝ) / 2) := Real.rpow_nonneg htp.le _
    calc t ^ ((n : ℝ) / 2) = t ^ ((n : ℝ) / 2) * 1 := (mul_one _).symm
      _ ≤ t ^ ((n : ℝ) / 2) * (C * t ^ (-(n : ℝ) / 2) * OMA.S_mo_308040.area n) :=
          mul_le_mul_of_nonneg_left hle htn
      _ = C * OMA.S_mo_308040.area n * (t ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) := by ring
      _ = C * OMA.S_mo_308040.area n := by rw [hmul, mul_one]
  have hlim : T ^ ((n : ℝ) / 2) ≤ C * OMA.S_mo_308040.area n := by
    have hc : Filter.Tendsto (fun t : ℝ => t ^ ((n : ℝ) / 2)) (nhdsWithin T (Set.Iio T))
        (nhds (T ^ ((n : ℝ) / 2))) :=
      ((Real.continuousAt_rpow_const T _ (Or.inl hT.ne')).tendsto).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hc
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using key t ht
  rw [div_le_iff₀ harea]
  exact hlim

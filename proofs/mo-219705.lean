import OMAStatements.S_mo_219705
import Mathlib

/-!
Each term of the finite sum is the indicator of [m_S, ∞) times (-1)^|S| t^(-2), where m_S ≥ 1 is
the product of the primes in S. Its integral over [1, ∞) is (-1)^|S| / m_S. Summing over the
subsets of P gives the expansion of ∏ (1 - 1/p).
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_219705.main := by
  intro P hP
  have key : ∀ (c a : ℝ), 1 ≤ c →
      Integrable (fun t : ℝ => (if c ≤ t then a else 0) * t ^ (-2 : ℝ)) (volume.restrict (Set.Ici 1)) ∧
      ∫ t in Set.Ici 1, (if c ≤ t then a else 0) * t ^ (-2 : ℝ) = a * c⁻¹ := by
    intro c a hc
    have hfun : (fun t : ℝ => (if c ≤ t then a else 0) * t ^ (-2 : ℝ)) =
        (Set.Ici c).indicator (fun t => a * t ^ (-2 : ℝ)) := by
      funext t
      simp only [Set.indicator_apply, Set.mem_Ici, ite_mul, zero_mul]
    rw [hfun]
    have hint : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ici 1) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
    refine ⟨Integrable.indicator (Integrable.const_mul hint a) measurableSet_Ici, ?_⟩
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hc), integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by linarith),
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hm : ∀ S ∈ P.powerset, (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    exact Nat.one_le_cast.mpr (Finset.prod_pos fun p hp => (hP p (hS hp)).pos)
  rw [integral_finsetSum _ (fun S hS => (key _ _ (hm S hS)).1),
    Finset.sum_congr rfl (fun S hS => (key _ _ (hm S hS)).2)]
  have h1 : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) = ∏ p ∈ P, (-(p : ℝ)⁻¹ + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_inv_distrib, Nat.cast_prod]

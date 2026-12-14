import OMAStatements.S_mo_366175
import Mathlib

/-!
Integrating an indicator on the unit interval cuts the upper endpoint down.
Apply the fundamental theorem for the linear identity. For the quadratic
identity the common support ends at the smaller of the two endpoints.
-/

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_366175.main := by
  intro n t c ht
  have cut {ι : Type} [Fintype ι] (u : ι → ℝ) (f : ι → ℝ → ℝ)
      (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hf : ∀ i, ContinuousOn (f i) (Icc 0 1)) :
      (∫ s in (0 : ℝ)..1, ∑ i, (Icc 0 (u i)).indicator (f i) s) =
        ∑ i, ∫ s in (0 : ℝ)..u i, f i s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rw [integral_finsetSum _ (fun i _ =>
      Integrable.indicator ((hf i).integrableOn_Icc) measurableSet_Icc)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc le_rfl (hu i).2),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hu i).1]
  constructor
  · intro h h' h0 hc hd
    have mul (i : Fin n) (s : ℝ) :
        (Icc 0 (t i)).indicator (fun _ => c i) s * h' s =
        (Icc 0 (t i)).indicator (fun x => c i * h' x) s := by
      by_cases hs : s ∈ Icc 0 (t i) <;> simp [indicator, hs]
    simp_rw [Finset.sum_mul, mul]
    rw [cut t (fun i x => c i * h' x) ht (fun i => continuousOn_const.mul hc)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have sub : uIcc 0 (t i) ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le (ht i).1]
      exact Icc_subset_Icc le_rfl (ht i).2
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (sub hx))
        (hc.mono sub).intervalIntegrable, h0, sub_zero]
  · have mul (i j : Fin n) (s : ℝ) :
        (Icc 0 (t i)).indicator (fun _ => c i) s *
        (Icc 0 (t j)).indicator (fun _ => c j) s =
        (Icc 0 (min (t i) (t j))).indicator (fun _ => c i * c j) s := by
      simp only [indicator, mem_Icc, le_min_iff]
      split_ifs <;> simp <;> grind
    have hb (p : Fin n × Fin n) : min (t p.1) (t p.2) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (ht _).1 (ht _).1, (min_le_left _ _).trans (ht _).2⟩
    have e := cut (fun p : Fin n × Fin n => min (t p.1) (t p.2))
      (fun p _ => c p.1 * c p.2) hb (fun _ => continuousOn_const)
    simp only [Fintype.sum_prod_type, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at e
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, mul]
    rw [e]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

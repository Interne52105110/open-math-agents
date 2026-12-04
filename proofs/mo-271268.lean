import OMAStatements.S_mo_271268
import Mathlib

/-!
Counterexample: f = 1/2 and g = 1/2 on [-1, 0], g x = x on (0, 1]. Both are integrable on [-1, 1]
with integral 1, g is positive there, but f / g = 1/(2x) on (0, 1] is not integrable,
because x⁻¹ is not interval integrable on [0, 1].
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_271268.main := by
  intro h
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => if x ≤ 0 then 1/2 else x := ⟨_, rfl⟩
  have hU : Icc (-1:ℝ) 1 = Icc (-1) 0 ∪ Ioc 0 1 :=
    (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have hD : Disjoint (Icc (-1:ℝ) 0) (Ioc 0 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  have hg1 : EqOn (fun _ => (1/2:ℝ)) g (Icc (-1) 0) := by
    intro x hx
    simp only [hg, if_pos hx.2]
  have hg2 : EqOn (fun x => x) g (Ioc 0 1) := by
    intro x hx
    simp only [hg, if_neg (not_le.mpr hx.1)]
  have hI1 : IntegrableOn g (Icc (-1) 0) :=
    (integrableOn_const (C := (1/2:ℝ)) measure_Icc_lt_top.ne).congr_fun hg1 measurableSet_Icc
  have hI2 : IntegrableOn g (Ioc 0 1) :=
    ((continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self).congr_fun
      hg2 measurableSet_Ioc
  have hgI : IntegrableOn g (Icc (-1) 1) := by
    rw [hU]
    exact hI1.union hI2
  have hgint : (∫ x in Icc (-1 : ℝ) 1, g x) = 1 := by
    rw [hU, setIntegral_union hD measurableSet_Ioc hI1 hI2,
      ← setIntegral_congr_fun measurableSet_Icc hg1, ← setIntegral_congr_fun measurableSet_Ioc hg2,
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num),
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hfI : IntegrableOn (fun _ => (1/2:ℝ)) (Icc (-1 : ℝ) 1) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hfint : (∫ _ in Icc (-1 : ℝ) 1, (1/2:ℝ)) = 1 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hf0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (fun _ => (1/2:ℝ)) x := fun _ _ => by norm_num
  have hg0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < g x := by
    intro x _
    rw [hg]
    by_cases hx : x ≤ 0
    · simp only [if_pos hx]
      norm_num
    · simp only [if_neg hx]
      linarith [not_le.mp hx]
  have hq := h (fun _ => (1/2:ℝ)) g hf0 hg0 hfI hgI hfint hgint
  have hq2 : IntegrableOn (fun x => (1/2:ℝ) / g x) (Ioc 0 1) :=
    hq.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    have h2 : IntegrableOn (fun x => 2 * ((1/2:ℝ) / g x)) (Ioc 0 1) := hq2.const_mul 2
    refine h2.congr_fun ?_ measurableSet_Ioc
    intro x hx
    have hgx : g x = x := (hg2 hx).symm
    show 2 * ((1/2:ℝ) / g x) = x⁻¹
    rw [hgx]
    ring
  have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hinv
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h01 | h0
  · norm_num at h01
  · exact h0 Set.left_mem_uIcc

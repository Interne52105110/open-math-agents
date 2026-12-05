import OMAStatements.S_mo_201004
import Mathlib

/-!
Choose nodes `t` maximising `|det (coll φ t)|` (a continuous function on the compact space
`Fin n → X`). By Cramer's rule, the coefficients `a i` expressing `(φ j x)_j` through the
columns of the collocation matrix satisfy `|a i| ≤ 1` after normalisation by the determinant,
since replacing a node by `x` cannot increase the maximal determinant. Hence
`det * spline x = ∑ a i * spline (t i)`, which gives the bound with constant `n`.
-/

open OMA.S_mo_201004 in
theorem OMA.solution : type_of% @OMA.S_mo_201004.main := by
  intro n _ X _ _ φ ⟨t₀, ht₀⟩
  have hcont : Continuous fun s : Fin n → X => |(coll φ s).det| := by
    refine (Continuous.matrix_det ?_).abs
    exact continuous_matrix fun j i => (φ j).continuous.comp (continuous_apply i)
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn ⟨t₀, Set.mem_univ _⟩ hcont.continuousOn
  have hmax : ∀ s, |(coll φ s).det| ≤ |(coll φ t).det| :=
    fun s => isMaxOn_iff.mp ht s (Set.mem_univ _)
  have hpos : 0 < |(coll φ t).det| := lt_of_lt_of_le (abs_pos.mpr ht₀) (hmax t₀)
  refine ⟨t, abs_pos.mp hpos, fun c x => ?_⟩
  set A := coll φ t
  set a := Matrix.cramer A (fun j => φ j x) with ha_def
  have ha : ∀ i, |a i| ≤ |A.det| := by
    intro i
    have hu : A.updateCol i (fun j => φ j x) = coll φ (Function.update t i x) := by
      ext j k
      rw [Matrix.updateCol_apply]
      simp only [coll, Matrix.of_apply, Function.update_apply]
      split_ifs <;> rfl
    rw [ha_def, Matrix.cramer_apply, hu]
    exact hmax _
  have hrow : ∀ j, ∑ i, φ j (t i) * a i = A.det * φ j x := by
    intro j
    exact congrFun (Matrix.mulVec_cramer A (fun j => φ j x)) j
  have key : A.det * spline φ c x = ∑ i, a i * spline φ c (t i) := by
    simp only [spline]
    calc A.det * ∑ j, c j * φ j x = ∑ j, c j * (A.det * φ j x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, c j * ∑ i, φ j (t i) * a i := Finset.sum_congr rfl fun j _ => by rw [hrow]
      _ = ∑ i, a i * ∑ j, c j * φ j (t i) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hb : ∀ i, |a i * spline φ c (t i)| ≤ |A.det| * ‖fun i => spline φ c (t i)‖ := by
    intro i
    rw [abs_mul]
    refine mul_le_mul (ha i) ?_ (abs_nonneg _) (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (fun i => spline φ c (t i)) i
  have hsum : |A.det| * |spline φ c x| ≤ |A.det| * ((n : ℝ) * ‖fun i => spline φ c (t i)‖) := by
    rw [← abs_mul, key]
    calc |∑ i, a i * spline φ c (t i)| ≤ ∑ i, |a i * spline φ c (t i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, |A.det| * ‖fun i => spline φ c (t i)‖ :=
          Finset.sum_le_sum fun i _ => hb i
      _ = |A.det| * ((n : ℝ) * ‖fun i => spline φ c (t i)‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact le_of_mul_le_mul_left hsum hpos

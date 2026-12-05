import OMAStatements.S_mo_47918
import Mathlib

/-!
Part 1: the radial cost is continuous and its sublevel set at level C = cost(c₀) lies in the
closed ball around p i₀ of radius r + √C (one term of the sum bounds the distance), which is
compact; a minimizer on that ball is a global minimizer.
Part 2: a² - b² = (a - b)(a + b) termwise, with |a - b| ≤ dist x y.
Part 3: take u i the unit vector from c towards p i (or u₀ when p i = c); for any unit v,
‖w - r v‖ ≥ |‖w‖ - r|.
Part 4: expand ‖(q i - m) + (m - c)‖² with q i = p i - r u i and m their mean; the cross terms
sum to zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_47918.main := by
  intro ι E _ _ _ _ _ p r i₀ c₀ u₀ hr hu₀
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun x => OMA.S_mo_47918.radialCost p r x) := by
      unfold OMA.S_mo_47918.radialCost
      fun_prop
    set C := OMA.S_mo_47918.radialCost p r c₀ with hC
    have hK : ∀ x, OMA.S_mo_47918.radialCost p r x ≤ C → dist x (p i₀) ≤ r + Real.sqrt C := by
      intro x hx
      have h1 : (dist (p i₀) x - r) ^ 2 ≤ OMA.S_mo_47918.radialCost p r x :=
        Finset.single_le_sum (f := fun i => (dist (p i) x - r) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ i₀)
      have h2 := Real.abs_le_sqrt (h1.trans hx)
      rw [dist_comm]
      linarith [le_abs_self (dist (p i₀) x - r)]
    obtain ⟨c, hcK, hmin⟩ := (isCompact_closedBall (p i₀) (r + Real.sqrt C)).exists_isMinOn
      ⟨c₀, Metric.mem_closedBall.2 (hK c₀ le_rfl)⟩ hcont.continuousOn
    have hcC : OMA.S_mo_47918.radialCost p r c ≤ C :=
      hmin (Metric.mem_closedBall.2 (hK c₀ le_rfl))
    refine ⟨c, Metric.mem_closedBall.1 hcK, fun x => ?_⟩
    by_cases hx : OMA.S_mo_47918.radialCost p r x ≤ C
    · exact hmin (Metric.mem_closedBall.2 (hK x hx))
    · linarith [not_le.1 hx]
  · intro x y
    unfold OMA.S_mo_47918.radialCost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 : |dist (p i) x - r - (dist (p i) y - r)| ≤ dist x y := by
      rw [show dist (p i) x - r - (dist (p i) y - r) = dist x (p i) - dist y (p i) by
        rw [dist_comm x, dist_comm y]; ring]
      exact abs_dist_sub_le x y (p i)
    have h2 := abs_add_le (dist (p i) x - r) (dist (p i) y - r)
    rw [show (dist (p i) x - r) ^ 2 - (dist (p i) y - r) ^ 2 =
      (dist (p i) x - r - (dist (p i) y - r)) * (dist (p i) x - r + (dist (p i) y - r)) by ring,
      abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg
  · intro c
    obtain ⟨u, hu1, hu2⟩ : ∃ u : ι → E, (∀ i, p i = c → u i = u₀) ∧
        (∀ i, p i ≠ c → u i = ‖p i - c‖⁻¹ • (p i - c)) :=
      ⟨fun i => if p i = c then u₀ else ‖p i - c‖⁻¹ • (p i - c), fun i h => if_pos h,
        fun i h => if_neg h⟩
    have key : ∀ i, ‖p i - (c + r • u i)‖ ^ 2 = (dist (p i) c - r) ^ 2 := by
      intro i
      by_cases h : p i = c
      · rw [hu1 i h, h, dist_self, show c - (c + r • u₀) = -(r • u₀) by abel, norm_neg,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu₀]
        ring
      · have hN : ‖p i - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
        rw [hu2 i h, show p i - (c + r • (‖p i - c‖⁻¹ • (p i - c))) =
            (1 - r * ‖p i - c‖⁻¹) • (p i - c) by rw [sub_smul, one_smul, smul_smul]; abel,
          norm_smul, Real.norm_eq_abs, dist_eq_norm, mul_pow, sq_abs]
        linear_combination (-2 * r * ‖p i - c‖ + r ^ 2 * (‖p i - c‖⁻¹ * ‖p i - c‖ + 1)) *
          inv_mul_cancel₀ hN
    refine ⟨u, fun i => ?_, ?_, fun v hv => ?_⟩
    · by_cases h : p i = c
      · rw [hu1 i h, hu₀]
      · rw [hu2 i h, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
    · unfold OMA.S_mo_47918.directionCost OMA.S_mo_47918.radialCost
      exact Finset.sum_congr rfl fun i _ => key i
    · unfold OMA.S_mo_47918.directionCost OMA.S_mo_47918.radialCost
      refine Finset.sum_le_sum fun i _ => ?_
      have h := abs_norm_sub_norm_le (p i - c) (r • v i)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hv i, mul_one] at h
      rw [dist_eq_norm, sub_add_eq_sub_sub]
      nlinarith [abs_nonneg (‖p i - c‖ - r), sq_abs (‖p i - c‖ - r), h]
  · intro u c
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    obtain ⟨m, hm⟩ : ∃ m, m = OMA.S_mo_47918.centerFor p u r := ⟨_, rfl⟩
    rw [← hm]
    have hm' : (Fintype.card ι : ℝ) • m = ∑ i, (p i - r • u i) := by
      rw [hm, OMA.S_mo_47918.centerFor, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hsum : ∑ i, (p i - r • u i - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, hm', sub_self]
    unfold OMA.S_mo_47918.directionCost
    calc ∑ i, ‖p i - (c + r • u i)‖ ^ 2
        = ∑ i, (‖p i - r • u i - m‖ ^ 2 + 2 * inner ℝ (p i - r • u i - m) (m - c) +
            ‖c - m‖ ^ 2) := Finset.sum_congr rfl fun i _ => by
          rw [show p i - (c + r • u i) = (p i - r • u i - m) + (m - c) by abel,
            norm_add_sq_real, norm_sub_rev m c]
      _ = ∑ i, ‖p i - r • u i - m‖ ^ 2 + 2 * inner ℝ (∑ i, (p i - r • u i - m)) (m - c) +
            (Fintype.card ι : ℝ) * ‖c - m‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_inner, Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ i, ‖p i - (m + r • u i)‖ ^ 2 + (Fintype.card ι : ℝ) * ‖c - m‖ ^ 2 := by
          rw [hsum, inner_zero_left, mul_zero, add_zero]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by
            rw [show p i - (m + r • u i) = p i - r • u i - m by abel]

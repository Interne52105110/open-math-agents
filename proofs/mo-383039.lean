import OMAStatements.S_mo_383039
import Mathlib

/-!
The sum of norms of the coefficients is continuous near the base point.
For a root of norm greater than one, bound each lower power by the
penultimate power and cancel that power in the monic equation.
-/

open OMA.S_mo_383039 in
theorem OMA.solution : type_of% @OMA.S_mo_383039.main := by
  have bound (n : ℕ) (V : Set (Fin n → ℂ)) (v : Fin n → ℂ)
      (g h : MvPolynomial (Fin n) ℂ) (hi : IsIntegralAt V v g h) :
      IsLocallyBoundedAt V v g h := by
    obtain ⟨d, p, q, hd, hq, eq⟩ := hi
    let B (w : Fin n → ℂ) := ∑ k, ‖MvPolynomial.eval w (p k) / MvPolynomial.eval w q‖
    have cq : ContinuousAt (fun w => MvPolynomial.eval w q) v :=
      (MvPolynomial.continuous_eval q).continuousAt
    have cb : ContinuousAt B v := by
      unfold B
      generalize (Finset.univ : Finset (Fin d)) = s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert i s h ih =>
        simp only [Finset.sum_insert h]
        exact (((MvPolynomial.continuous_eval (p i)).continuousAt.div cq hq).norm).add ih
    have near : ∀ᶠ w in nhds v, MvPolynomial.eval w q ≠ 0 ∧ B w < B v + 1 :=
      (cq.eventually_ne hq).and (cb.eventually (gt_mem_nhds (by linarith : B v < B v + 1)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp near
    refine ⟨r, hr, max 1 (B v + 1), ?_⟩
    intro w hw hdist hh
    obtain ⟨hne, hb⟩ := hball hdist
    let z := MvPolynomial.eval w g / MvPolynomial.eval w h
    change ‖z‖ ≤ _
    by_cases small : ‖z‖ ≤ 1
    · exact small.trans (le_max_left _ _)
    have hz := lt_of_not_ge small
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ hb.le
    apply le_of_mul_le_mul_right _ (pow_pos (lt_trans zero_lt_one hz) (d - 1))
    calc
      ‖z‖ * ‖z‖ ^ (d - 1) = ‖z ^ d‖ := by
        rw [norm_pow, ← pow_succ', Nat.sub_add_cancel hd]
      _ = ‖∑ k : Fin d, (MvPolynomial.eval w (p k) / MvPolynomial.eval w q) * z ^ k.val‖ := by
        exact (congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left (eq w hw hh hne))).trans (norm_neg _)
      _ ≤ _ := by
        unfold B
        rw [Finset.sum_mul]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz.le (by omega)) (norm_nonneg _)
  exact ⟨bound, fun n V v hn g h hi => hn g h (bound n V v g h hi)⟩

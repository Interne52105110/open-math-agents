import OMAStatements.S_mo_480102
import Mathlib

/-!
Expanding each product of sums, the approximation equals the sum over all tuples a of the weight
product, retained when U a = the product of the upper endpoints of the bins of a is at most X.
Since x a ≤ U a ≤ c ^ k * x a, the two retained sums differ only on tuples with
x a ≤ X < U a, where X < c ^ k * x a; bound the absolute value of the difference termwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w _ hb x approx
  show |(∑ a : Fin k → Fin N, if (∏ i, ((a i).val + 1 : ℝ)) ≤ X then ∏ i, w i (a i) else 0)
      - approx| ≤ ∑ a : Fin k → Fin N, if X < c ^ k * (∏ i, ((a i).val + 1 : ℝ)) ∧
        (∏ i, ((a i).val + 1 : ℝ)) ≤ X then |∏ i, w i (a i)| else 0
  have key : ∀ b : Fin k → Fin M, (∏ i, ∑ a : Fin N, if label a = b i then w i a else 0) =
      ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0 := by
    intro b
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : ∀ i, label (a i) = b i
    · rw [if_pos (funext h)]
      exact Finset.prod_congr rfl fun i _ => if_pos (h i)
    · rw [if_neg (fun he => h (fun i => congrFun he i))]
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have happrox : approx = ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
    have h1 : approx = ∑ b : Fin k → Fin M, ∑ a : Fin k → Fin N,
        if (fun i => label (a i)) = b then
          (if (∏ i, upper (b i)) ≤ X then ∏ i, w i (a i) else 0) else 0 := by
      show (∑ b : Fin k → Fin M, if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, (if label a = b i then w i a else 0) else 0) = _
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hP : (∏ i, upper (b i)) ≤ X
      · rw [if_pos hP, key b]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [if_pos hP]
      · rw [if_neg hP]
        simp [hP]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_ite_eq]
  rw [happrox, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hxU : (∏ i, ((a i).val + 1 : ℝ)) ≤ ∏ i, upper (label (a i)) :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hb (a i)).1)
  have hUc : (∏ i, upper (label (a i))) ≤ c ^ k * ∏ i, ((a i).val + 1 : ℝ) := by
    have hc : c ^ k * ∏ i, ((a i).val + 1 : ℝ) = ∏ i, (c * ((a i).val + 1 : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc]
    exact Finset.prod_le_prod (fun i _ => le_trans (by positivity) (hb (a i)).1)
      (fun i _ => (hb (a i)).2)
  by_cases h1 : (∏ i, ((a i).val + 1 : ℝ)) ≤ X
  · by_cases h2 : (∏ i, upper (label (a i))) ≤ X
    · rw [if_pos h1, if_pos h2, sub_self, abs_zero]
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    · have hc' : X < c ^ k * (∏ i, ((a i).val + 1 : ℝ)) ∧ (∏ i, ((a i).val + 1 : ℝ)) ≤ X :=
        ⟨by linarith [not_le.1 h2], h1⟩
      rw [if_pos h1, if_neg h2, sub_zero]
      exact le_of_eq (if_pos hc').symm
  · have h2 : ¬ (∏ i, upper (label (a i))) ≤ X := fun h => h1 (hxU.trans h)
    rw [if_neg h1, if_neg h2, sub_self, abs_zero]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl

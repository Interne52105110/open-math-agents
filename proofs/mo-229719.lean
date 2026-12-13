import OMAStatements.S_mo_229719
import Mathlib

/-!
Swap the two derivative indices and add. Anticommutation cancels off-diagonal terms and real scalar multiplication permits cancellation of two.
-/

open OMA.S_mo_229719 in
theorem OMA.solution : type_of% @OMA.S_mo_229719.main := by
  intro n A V _ _ _ _ _ _ e ε d hs ha hl hc
  let D := cliffordDirac e d
  have sqD (v : V) : D (D v) = ∑ i, ε i • d i (d i v) := by
    let F := fun i j => (e i * e j) • d i (d j v)
    have h : D (D v) = ∑ i, ∑ j, F i j := by
      simp only [D, cliffordDirac, map_sum, hl, Finset.smul_sum, F, mul_smul]
    have h2 : (2 : ℝ) • D (D v) = (2 : ℝ) • ∑ i, ε i • d i (d i v) := by
      rw [two_smul, h]
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
      · simp only [F, hs, smul_assoc, one_smul, two_smul]
      · intro j _ hj
        unfold F
        rw [hc j i, ← add_smul, ha i j (Ne.symm hj), zero_smul]
      · simp
    have he := congrArg (fun w : V => (2 : ℝ)⁻¹ • w) h2
    simpa only [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using he
  refine ⟨sqD, ?_⟩
  intro hn t ht htd v
  have h : D (D v) = -(∑ i, d i (d i v)) := by
    simp [sqD, hn, Finset.sum_neg_distrib]
  have comm : D (t v) = t (D v) := by simp [D, cliffordDirac, ht, htd]
  have sub (x y : V) : D (x-y) = D x - D y := by
    simp [D, cliffordDirac, smul_sub, Finset.sum_sub_distrib]
  have add (x y : V) : D (x+y) = D x + D y := by
    simp [D, cliffordDirac, smul_add, Finset.sum_add_distrib]
  change t (t v - D v) + D (t v - D v) = _ ∧ t (t v + D v) - D (t v + D v) = _
  rw [map_sub, sub, map_add, add, comm, h]
  constructor <;> abel

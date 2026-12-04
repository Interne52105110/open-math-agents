import OMAStatements.S_mo_61999
import Mathlib

/-!
Part (1): induction on k, peeling off the last term of the sum and pulling one factor T out of
every other term. Part (2): the map S is (a+b)-Lipschitz at the origin, so the iterates are
bounded by (a+b)^k * norm x, which tends to zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_61999.main := by
  intro n T f x S
  have hS : ∀ y, S y = T y + f y := fun y => rfl
  have h1 : ∀ k : ℕ, S^[k] x = (T ^ k) x + ∑ i ∈ Finset.range k,
      (T ^ (k-1-i)) (f (S^[i] x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsum : ∑ i ∈ Finset.range k, (T ^ (k + 1 - 1 - i)) (f (S^[i] x))
          = T (∑ i ∈ Finset.range k, (T ^ (k - 1 - i)) (f (S^[i] x))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' := Finset.mem_range.mp hi
        have e : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
        rw [e, pow_succ', Module.End.mul_apply]
      have e2 : k + 1 - 1 - k = 0 := by omega
      rw [Function.iterate_succ_apply', hS, Finset.sum_range_succ, hsum, e2, pow_zero,
        Module.End.one_apply, ← add_assoc]
      congr 1
      rw [ih, map_add, pow_succ', Module.End.mul_apply]
  refine ⟨h1, ?_⟩
  intro a b ha hb hab hT hf
  have hSb : ∀ y, ‖S y‖ ≤ (a + b) * ‖y‖ := by
    intro y
    rw [hS, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hT y) (hf y))
  have hk : ∀ k : ℕ, ‖S^[k] x‖ ≤ (a + b) ^ k * ‖x‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_comm ((a + b) ^ k) (a + b), mul_assoc]
      exact (hSb _).trans (mul_le_mul_of_nonneg_left ih (add_nonneg ha hb))
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (add_nonneg ha hb) hab).mul_const ‖x‖
  rw [zero_mul] at h0
  exact squeeze_zero_norm hk h0

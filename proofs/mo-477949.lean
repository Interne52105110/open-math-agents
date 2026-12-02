import OMAStatements.S_mo_477949
import Mathlib

/-!
Reindex the right-hand side by the bijection `e`, so that it is a sum over groups `s` and positions `k`.
For a fixed group, the left-hand side adds `B` copies of the weighted group mean, and `B` times the mean
of the `B` values is their sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  have hB' : (B : ℝ) ≠ 0 := by positivity
  unfold OMA.S_mo_477949.cost
  rw [← e.sum_comp (fun i => ∑ j : Fin p, w j * x i j), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc ∑ _i : Fin B, ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / B)
      = (B : ℝ) * ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j : Fin p, w j * ∑ k : Fin B, x (e (s, k)) j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
    _ = ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s, k)) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

import OMAStatements.S_mo_253672
import Mathlib

/-!
Evaluate the zeta convolution, then reindex the inversion formula by the first divisor.
-/

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_253672.main := by
  refine ⟨?_, fun _ _ h => isMultiplicative_moebius.map_mul_of_coprime h, ?_⟩
  · intro n
    rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]
  · intro f g h n hn
    have e := sum_eq_iff_sum_mul_moebius_eq.mp h n hn
    rw [← Nat.map_div_right_divisors, Finset.sum_map] at e
    simp only [Int.cast_id] at e
    exact e

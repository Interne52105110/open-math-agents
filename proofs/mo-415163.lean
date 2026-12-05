import OMAStatements.S_mo_415163
import Mathlib

/-!
Both sides are the same finite sum, term by term: after the change of index K = j + j' - k in
the innermost sum, the denominators rising (x+y+1) K * falling (x+y-1) (A+B-K) agree (a falling
factorial of x+y+K of length K is a rising factorial of x+y+1), the factorials agree, and the signs
agree since (-1)^k = (-1)^(j+j') * (-1)^K. The remaining identity holds in any field, inverses of
zero included, so `ring` closes it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415163.main := by
  intro F _ x y A B
  simp only [OMA.S_mo_415163.coefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun j' hj' =>
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hj hj' hi hr
  refine Finset.sum_nbij' (fun k => j + j' - k) (fun K => j + j' - K) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro K hK
    simp only [Finset.mem_range, Finset.mem_Icc] at hK ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    omega
  · intro K hK
    simp only [Finset.mem_Icc] at hK
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    obtain ⟨K, hK⟩ : ∃ K, K = j + j' - k := ⟨_, rfl⟩
    rw [← hK]
    have h1 : j - i + (j' - r) + r + i - k = K := by omega
    have h2 : k + (B - j') + (A - j) = A + B - K := by omega
    have h3 : B - j' + (A - j) + k = A + B - K := by omega
    have h4 : j - i + (j' - r) + r + i + (B - j') + (A - j) + 1 = A + B + 1 := by omega
    have h5 : ((-1 : F)) ^ k = (-1) ^ (j + j') * (-1) ^ K := by
      have hjk : j + j' = K + k := by omega
      have P : ((-1 : F)) ^ K * (-1) ^ K = 1 := by
        rw [← mul_pow]
        norm_num
      rw [hjk, pow_add]
      linear_combination (-(-1 : F) ^ k) * P
    have e1 : Polynomial.eval (x - 1 + (i : F)) (descPochhammer F i) =
        Polynomial.eval x (ascPochhammer F i) := by
      rw [descPochhammer_eval_eq_ascPochhammer, add_sub_cancel_right, sub_add_cancel]
    have e2 : Polynomial.eval (y - 1 + (r : F)) (descPochhammer F r) =
        Polynomial.eval y (ascPochhammer F r) := by
      rw [descPochhammer_eval_eq_ascPochhammer, add_sub_cancel_right, sub_add_cancel]
    have e3 : Polynomial.eval (x + y + (K : F)) (descPochhammer F K) =
        Polynomial.eval (x + y + 1) (ascPochhammer F K) := by
      rw [descPochhammer_eval_eq_ascPochhammer, add_sub_cancel_right]
    simp only [OMA.S_mo_415163.summand, OMA.S_mo_415163.generalizedChoose,
      OMA.S_mo_415163.rising, OMA.S_mo_415163.falling, h1, h2, h3, h4, h5, e1, e2, e3,
      div_eq_mul_inv, mul_inv, inv_inv]
    ring

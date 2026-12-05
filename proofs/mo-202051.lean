import OMAStatements.S_mo_202051
import Mathlib

/-!
First, by strong induction and the projective bundle relation, push (u ^ a) = coeff k C a.
Then expand (piPull D + q • E) ^ n by the binomial theorem: the term without E gives dx (D ^ n),
and each term with E ^ (a + 1) is pushed to the center using j E = -u and the projection formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202051.main := by
  intro X Y Z P _ _ _ _ _ _ _ _ n k _ _ piPull inc j p dx dy dz push E u C h1 h2 h3 h4 h5 h6 h7 D q
  have hpush : ∀ a, push (u ^ a) = OMA.S_mo_202051.coeff k C a := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rw [OMA.S_mo_202051.coeff]
      by_cases hlt : a < k
      · rw [dif_pos hlt]
        exact h6 a hlt
      · rw [dif_neg hlt]
        have ha : u ^ a = -∑ i : Fin k, p (C i) * u ^ (a - k + i.val) := by
          rw [show u ^ a = u ^ (a - k) * u ^ k by rw [← pow_add, Nat.sub_add_cancel (by omega)],
            h7, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add]
          ring
        rw [ha, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h5, ih _ (by have := i.isLt; omega)]
  have term : ∀ a, dy ((q • E) ^ (a + 1) * (piPull D) ^ (n - (a + 1)) * ((n.choose (a + 1) : ℕ) : Y)) =
      (n.choose (a + 1) : ℚ) * q ^ (a + 1) * (-1) ^ a *
        dz ((inc D) ^ (n - (a + 1)) * OMA.S_mo_202051.coeff k C a) := by
    intro a
    have e : (q • E) ^ (a + 1) * (piPull D) ^ (n - (a + 1)) * ((n.choose (a + 1) : ℕ) : Y) =
        ((n.choose (a + 1) : ℚ) * q ^ (a + 1)) • ((piPull D) ^ (n - (a + 1)) * E ^ a * E) := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
      ring
    rw [e, map_smul, smul_eq_mul, h4, map_mul, map_pow, map_pow, h2, h3, ← map_pow]
    rcases Nat.even_or_odd a with he | ho
    · rw [he.neg_pow u, he.neg_one_pow, h5, hpush, mul_one]
    · rw [ho.neg_pow u, ho.neg_one_pow, mul_neg (p _), map_neg, h5, hpush, map_neg]
      ring
  have h0 : dy ((q • E) ^ 0 * (piPull D) ^ (n - 0) * ((n.choose 0 : ℕ) : Y)) = dx (D ^ n) := by
    rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ← map_pow, h1]
  rw [add_comm (piPull D), add_pow, Finset.sum_range_succ', map_add, map_sum, h0, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => term a

import OMAStatements.S_mo_349251
import Mathlib

/-!
Pair opposite indices in the diagonal sum. Expand each bracket into
single terms and rotate the three finite sums to a common order.
Invariance identifies the three coefficients.
-/

open OMA.S_mo_349251 Finsupp in
theorem OMA.solution : type_of% @OMA.S_mo_349251.main := by
  intro k L _ _ _ κ sy inv
  let C := fun (m n : ℤ) (x y : L) => if m+n = 0 then (m : k) * κ x y else 0
  constructor
  · intro u
    let T := fun m n => C m n (u m) (u n)
    let P := fun m n => if m < n then T m n else 0
    have skew (m n : ℤ) : T m n = P m n - P n m := by
      unfold P T C
      by_cases h : m+n = 0
      · have e : n = -m := by omega
        rw [if_pos h, if_pos (show n+m = 0 by omega), sy (u n) (u m)]
        rcases lt_trichotomy m n with a|a|a
        · rw [if_pos a, if_neg a.not_gt, sub_zero]
        · have z : m = 0 := by omega
          subst n m
          simp
        · rw [if_neg a.not_gt, if_pos a, e]
          simp
      · rw [if_neg h, if_neg (show n+m ≠ 0 by omega)]
        simp
    change ∑ m ∈ u.support, ∑ n ∈ u.support, T m n = 0
    simp_rw [skew, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  · intro u v w
    let F := fun (x y z : ℤ →₀ L) (m n p : ℤ) =>
      C (m+n) p ⁅x m,y n⁆ (z p)
    have expand (x y z : ℤ →₀ L) : loopCocycle κ (loopBracket x y) z =
        ∑ m ∈ x.support, ∑ n ∈ y.support, ∑ p ∈ z.support, F x y z m n p := by
      let B : (ℤ →₀ L) →+ k :=
        { toFun := fun t => loopCocycle κ t z
          map_zero' := by simp [loopCocycle]
          map_add' := by
            intro a b
            unfold loopCocycle
            apply Finsupp.sum_add_index'
            · intro i
              simp
            · intro i r s
              unfold Finsupp.sum
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j _
              by_cases e : i+j = 0
              · simp [e,mul_add]
              · simp [e] }
      change B (∑ m ∈ x.support, ∑ n ∈ y.support, single (m+n) ⁅x m,y n⁆) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      unfold B
      change loopCocycle κ (single (m+n) ⁅x m,y n⁆) z = _
      unfold loopCocycle
      rw [Finsupp.sum_single_index (by simp)]
      rfl
    have cyc (x y z : L) : κ ⁅x,y⁆ z = κ ⁅y,z⁆ x := by
      have e := inv x z y
      rw [← lie_skew y x, map_neg, LinearMap.neg_apply, sy x] at e
      linear_combination -e
    rw [expand, expand, expand]
    rw [Finset.sum_comm (s := w.support) (t := u.support)]
    have rot : (∑ n ∈ v.support, ∑ p ∈ w.support, ∑ m ∈ u.support, F v w u n p m) =
        ∑ m ∈ u.support, ∑ n ∈ v.support, ∑ p ∈ w.support, F v w u n p m := by
      rw [Finset.sum_comm (s := u.support)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [rot, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro m _
    rw [Finset.sum_comm (s := w.support), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro n _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro p _
    unfold F C
    rw [cyc (u m) (v n) (w p), cyc (v n) (w p) (u m)]
    by_cases h : m+n+p = 0
    · rw [if_pos h, if_pos (by omega), if_pos (by omega), ← add_mul, ← add_mul]
      have e : m+n+(n+p)+(p+m) = 0 := by omega
      rw [← Int.cast_add, ← Int.cast_add, e, Int.cast_zero, zero_mul]
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), add_zero, add_zero]

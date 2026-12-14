import OMAStatements.S_mo_491075
import Mathlib

/-!
Use polynomial extensionality on an infinite box. Raise the quotient of the
two roots to a power giving a primitive p-th root. The ultrametric inequality
bounds each factor in the product for p by the original distance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_491075.main := by
  constructor
  · intro K _ d S hS P h
    apply MvPolynomial.funext_set (fun _ => S) (fun _ => hS)
    intro x hx
    rw [map_zero]
    exact h x (fun i => hx i (Set.mem_univ i))
  intro p hp K _ hu hn _ x y a b hx hy hne
  have pp : p.Prime := hp.out
  have hy1 : ‖y‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg y) zero_le_one (pow_ne_zero b pp.ne_zero)).mp
    rw [← norm_pow, hy, norm_one, one_pow]
  have hy0 : y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hy1
    exact zero_ne_one hy1
  let z := x / y
  have hz : z ^ (p ^ (a + b)) = 1 := by
    dsimp [z]
    rw [div_pow, pow_add, pow_mul, hx, mul_comm (p ^ a), pow_mul, hy, one_pow, one_pow, div_one]
  have hz1 : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one (pow_ne_zero (a + b) pp.ne_zero)).mp
    rw [← norm_pow, hz, norm_one, one_pow]
  have he : ∀ n : ℕ, z ^ (p ^ n) = 1 → ∃ m : ℕ, IsPrimitiveRoot (z ^ m) p := by
    intro n
    induction n with
    | zero =>
      intro e
      rw [pow_zero, pow_one] at e
      exact (hne ((div_eq_one_iff_eq hy0).mp e)).elim
    | succ n ih =>
      intro e
      rw [pow_succ, pow_mul] at e
      rcases pp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one e) with h | h
      · exact ih (orderOf_eq_one_iff.mp h)
      · exact ⟨p ^ n, IsPrimitiveRoot.iff_orderOf.mpr h⟩
  obtain ⟨m, hm⟩ := he _ hz
  have bound (n : ℕ) : ‖1 - z ^ n‖ ≤ ‖x - y‖ := by
    induction n with
    | zero => rw [pow_zero, sub_self, norm_zero]; exact norm_nonneg _
    | succ n ih =>
      rw [pow_succ, show 1 - z ^ n * z = (1 - z ^ n) * z + (1 - z) by ring]
      apply (hu _ _).trans
      rw [norm_mul, hz1, mul_one, norm_sub_rev (1 : K) z]
      apply max_le ih
      rw [show z - 1 = (x - y) / y by dsimp [z]; rw [sub_div, div_self hy0],
        norm_div, hy1, div_one]
  have hm' : IsPrimitiveRoot (z ^ m) (p - 1 + 1) := by
    rw [Nat.sub_add_cancel pp.pos]
    exact hm
  have prod := hm'.prod_one_sub_pow_eq_order
  have cast : ((p - 1 : ℕ) : K) + 1 = (p : K) := by
    rw [← Nat.cast_succ]
    exact congrArg (fun n : ℕ => (n : K)) (Nat.sub_add_cancel pp.pos)
  rw [cast] at prod
  rw [← hn, ← prod, norm_prod]
  calc
    _ ≤ ∏ _i ∈ Finset.range (p - 1), ‖x - y‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      rw [← pow_mul]
      exact bound _
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

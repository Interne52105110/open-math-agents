import OMAStatements.S_mo_457170
import Mathlib

/-!
(a) and (b) are instances. For (c) take f = (X - x)^2 and g = p^(2n+1) with n large, so that
y lies in the second trace. A point in both traces would satisfy |z - x|^2 = p^(-(2n+1)),
impossible since the left side is an even power of p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457170.main := by
  intro p _
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro x y hxy
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hd : 0 < ‖y - x‖ ^ 2 := by
    have : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (Padic.norm_p_lt_one (p := p))
  set c : ℚ_[p] := (p : ℚ_[p]) ^ (2 * n + 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hcn : ‖c‖ < ‖y - x‖ ^ 2 := by
    rw [hc, norm_pow]
    exact lt_of_le_of_lt
      (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (by omega)) hn
  have e1 : ∀ z : ℚ_[p], ((Polynomial.X - Polynomial.C x) ^ 2).eval z = (z - x) ^ 2 :=
    fun z => by simp
  have e2 : ∀ z : ℚ_[p], (Polynomial.C c).eval z = c := fun _ => Polynomial.eval_C
  refine ⟨(Polynomial.X - Polynomial.C x) ^ 2, Polynomial.C c,
    ⟨0, Polynomial.C c⁻¹, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1]
  · ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    show ‖Polynomial.eval z ((Polynomial.X - Polynomial.C x) ^ 2)‖ ≤
        ‖Polynomial.eval z (Polynomial.C c)‖ ∨
      ‖Polynomial.eval z (Polynomial.C c)‖ ≤
        ‖Polynomial.eval z ((Polynomial.X - Polynomial.C x) ^ 2)‖
    exact le_total _ _
  · rw [Set.disjoint_left]
    intro z h1 h2
    have h1' : ‖(z - x) ^ 2‖ ≤ ‖c‖ := by
      rw [← e1 z, ← e2 z]
      exact h1
    have h2' : ‖c‖ ≤ ‖(z - x) ^ 2‖ := by
      rw [← e1 z, ← e2 z]
      exact h2
    have heq : ‖z - x‖ ^ 2 = ‖c‖ := by
      rw [← norm_pow]
      exact le_antisymm h1' h2'
    have hz : z - x ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at heq
      exact hc0 (norm_eq_zero.1 heq.symm)
    rw [Padic.norm_eq_zpow_neg_valuation hz, hc, Padic.norm_p_pow, ← zpow_natCast,
      ← zpow_mul] at heq
    have := zpow_right_injective₀ (by linarith) hp.ne' heq
    push_cast at this
    omega
  · show ‖Polynomial.eval x ((Polynomial.X - Polynomial.C x) ^ 2)‖ ≤
      ‖Polynomial.eval x (Polynomial.C c)‖
    rw [e1, e2, sub_self, zero_pow two_ne_zero, norm_zero]
    exact norm_nonneg _
  · show ‖Polynomial.eval y (Polynomial.C c)‖ ≤
      ‖Polynomial.eval y ((Polynomial.X - Polynomial.C x) ^ 2)‖
    rw [e1, e2]
    exact hcn.le.trans (norm_pow _ _).ge

import OMAStatements.S_mo_248252
import Mathlib

/-!
Let B = X + prod over s in S of (X - s). Then B(s) = s on S and B(0) = prod (-s) is nonzero.
Take f = 1 (coefficients 1, 0, 0, ...) and g x = B(x) / x, whose expansion in powers x ^ (n - 1)
has the coefficients of B, a finite sum. On S, g s = s / s = 1 = f s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro S hS
  obtain ⟨B, hB⟩ : ∃ B : Polynomial ℝ,
      B = Polynomial.X + ∏ s ∈ S, (Polynomial.X - Polynomial.C s) := ⟨_, rfl⟩
  have hBs : ∀ s ∈ S, B.eval s = s := by
    intro s hs
    rw [hB, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_prod,
      Finset.prod_eq_zero hs (by simp), add_zero]
  have hB0 : B.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hB, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_prod, zero_add, Finset.prod_ne_zero_iff]
    intro s hs
    have hs0 := (hS (Finset.mem_coe.2 hs)).1
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h0
    linarith
  refine ⟨fun _ => 1, fun x => B.eval x / x, fun n => if n = 0 then 1 else 0,
    fun n => B.coeff n, by simp, hB0, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · have h := hasSum_single (f := fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) * x ^ (n : ℝ))
        0 (fun b hb => by simp [hb])
      simpa using h
    · have heq : B.eval x / x =
          ∑ n ∈ Finset.range (B.natDegree + 1), B.coeff n * x ^ ((n : ℝ) - 1) := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro n _
        rw [Real.rpow_sub_one hx.1.ne', Real.rpow_natCast, mul_div_assoc]
      show HasSum (fun n : ℕ => B.coeff n * x ^ ((n : ℝ) - 1)) (B.eval x / x)
      rw [heq]
      refine hasSum_sum_of_ne_finset_zero ?_
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      show B.coeff n * x ^ ((n : ℝ) - 1) = 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro s hs
    show (1 : ℝ) = B.eval s / s
    rw [hBs s hs, div_self (hS (Finset.mem_coe.2 hs)).1.ne']

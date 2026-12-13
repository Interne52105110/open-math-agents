import OMAStatements.S_mse_4973515
import Mathlib

/-!
Multiply the time bound by a natural number dominating the ratio of rates.
The verifier and its certificate length bound are unchanged.
-/

open OMA.S_mse_4973515 in
theorem OMA.solution : type_of% @OMA.S_mse_4973515.main := by
  intro r hr
  have scale {α : Type} {e : α → List Bool} {f : α → Bool} {a b : ℝ}
      (ha : 0 < a) (h : ClockPolytime e a f) : ClockPolytime e b f := by
    obtain ⟨M, p, hM, hp⟩ := h
    obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
    refine ⟨M, Polynomial.C n * p, hM, fun x => ?_⟩
    obtain ⟨run, ht⟩ := hp x
    refine ⟨run, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul]
    calc
      _ ≤ ((n : ℝ) * a) * run.steps :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hn).le (by positivity)
      _ = _ := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have he {α : Type} (e : α → List Bool) (f : α → Bool) :
      ClockPolytime e r f ↔ ClockPolytime e 1 f :=
    ⟨scale hr, scale one_pos⟩
  simp only [P, NP, he, and_self]

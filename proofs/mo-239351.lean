import OMAStatements.S_mo_239351
import Mathlib

/-!
Since 0 ≤ q ≤ 1 and n + 1 ≤ (n + 1)^2, each term q^((n+1)^2) is at most q^(n+1) = q * q^n.
Comparison with the geometric series gives summability and the bound q * (1 - q)⁻¹ = q / (1 - q).
-/

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq0 hq1
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := fun n => by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
  have hnn : ∀ n : ℕ, 0 ≤ q ^ ((n + 1) ^ 2) := fun n => pow_nonneg hq0 _
  have hg : Summable (fun n : ℕ => q * q ^ n) := (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hs := Summable.of_nonneg_of_le hnn hle hg
  refine ⟨hs, ?_⟩
  calc ∑' n : ℕ, q ^ ((n + 1) ^ 2) ≤ ∑' n : ℕ, q * q ^ n := hs.tsum_le_tsum hle hg
    _ = q / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

import OMAStatements.S_mse_1726236
import Mathlib

/-!
Every prime factor in the product is positive since the prime exceeds one.
Split off the last index and simplify its contribution in the two cases.
-/

open OMA.S_mse_1726236 in
theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have large (p : ℕ) (hp : p.Prime) : 1 < (p : ℚ) := by
    exact_mod_cast hp.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p _
    split
    next hp =>
      have h := large p hp
      exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith : 0 < (p : ℚ))).mpr h))
    next => exact zero_lt_one
  · intro p hp
    have h := large p hp
    have h₀ : 0 < (p : ℚ) := by linarith
    have h₁ : 0 < (p : ℚ) - 1 := by linarith
    unfold product
    rw [Nat.sub_add_cancel hp.pos, Finset.prod_range_succ, if_pos hp,
      show 1 - 1 / (p : ℚ) = (p - 1 : ℚ) / p by
        rw [sub_div, div_self h₀.ne'], inv_div]
    field_simp
    ring
  · intro n hn h
    unfold product
    rw [Nat.sub_add_cancel hn, Finset.prod_range_succ, if_neg h, mul_one]

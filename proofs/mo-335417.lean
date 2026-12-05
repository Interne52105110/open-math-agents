import OMAStatements.S_mo_335417
import Mathlib

/-!
Take `k = |D|` (the cast of `|D|` to `ℚ` is `|(D : ℚ)|`). If `|D| / 2 = 1 / 3` in `ℚ`, then
`3 * |D| = 2` in `ℤ`, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by rw [Int.cast_abs]⟩, ?_⟩
  intro h
  have h3 : (3 : ℚ) * |(D : ℚ)| = 2 := by linarith
  rw [← Int.cast_abs] at h3
  have h4 : (3 : ℤ) * |D| = 2 := by exact_mod_cast h3
  generalize |D| = a at h4
  omega

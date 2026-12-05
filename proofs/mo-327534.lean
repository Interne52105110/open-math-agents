import OMAStatements.S_mo_327534
import Mathlib

/-!
Take the feet of the three altitudes: `a = x`, `b = x / (x ^ 2 + y ^ 2)` and
`c = (1 - x) / ((x - 1) ^ 2 + y ^ 2)`. With `K = (x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2)` and
`E = x ^ 2 + y ^ 2 - x`, the velocities `(-E, -y) / K`, `(-E, y) / K` and
`(y ^ 2 - x ^ 2 + x, y * (1 - 2 * x)) / K` with the times `(1 - x) * (x ^ 2 + y ^ 2)`,
`x * ((x - 1) ^ 2 + y ^ 2)` and `E` satisfy all the equations, which are polynomial identities
after clearing denominators.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327534.main := by
  intro x y hx0 hx1 hy hxy
  have hD1 : 0 < x ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hx0 2) (sq_nonneg y)
  have hD2 : 0 < (x - 1) ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy 2)
  have hD1' : x ^ 2 + y ^ 2 ≠ 0 := hD1.ne'
  have hD2' : (x - 1) ^ 2 + y ^ 2 ≠ 0 := hD2.ne'
  have hE : 0 < x ^ 2 + y ^ 2 - x := by linarith
  refine ⟨x, x / (x ^ 2 + y ^ 2), (1 - x) / ((x - 1) ^ 2 + y ^ 2), hx0, hx1, div_pos hx0 hD1,
    (div_lt_one hD1).mpr hxy, div_pos (by linarith) hD2,
    (div_lt_one hD2).mpr (by nlinarith), ?_⟩
  intro p q r
  refine ⟨(-(x ^ 2 + y ^ 2 - x) / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2)),
      -y / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2))),
    (-(x ^ 2 + y ^ 2 - x) / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2)),
      y / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2))),
    ((y ^ 2 - x ^ 2 + x) / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2)),
      y * (1 - 2 * x) / ((x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2))),
    (1 - x) * (x ^ 2 + y ^ 2), x * ((x - 1) ^ 2 + y ^ 2), x ^ 2 + y ^ 2 - x,
    mul_pos (by linarith) hD1, mul_pos hx0 hD2, hE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_327534.travel, p, r]
    constructor <;> field_simp <;> ring
  · simp only [OMA.S_mo_327534.travel, p, q]
    constructor <;> field_simp <;> ring
  · simp only [OMA.S_mo_327534.travel, q, r]
    constructor <;> field_simp <;> ring
  · simp only [OMA.S_mo_327534.bounce]
    constructor <;> ring
  · simp only [OMA.S_mo_327534.bounce]
    constructor <;> field_simp <;> ring
  · simp only [OMA.S_mo_327534.bounce]
    constructor <;> field_simp <;> ring

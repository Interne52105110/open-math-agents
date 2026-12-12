import OMAStatements.S_mo_429409
import Mathlib

/-!
Witnesses `X = [[0, 12], [1, 0]]` and `Y = [[4, 7], [0, 10]]` in `SL(2, 13)`; then
`XY = [[0, 3], [4, 7]]` has trace `7`, a root of `t^3 + t^2 - 2t - 1`, so it has order `7`.
All finite claims are checked by `decide +kernel`; transitivity uses explicit words found by
a breadth-first search from the coset `6`. The abelianization claim is proved in the
commutative monoid built from `op`: `(xyz)^6 = 1` gives `z^6 = 1`, so `z = z^7 = 1`, then
`xy = 1` and `x = x^3 = (xy)^3 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429409.main := by
  dsimp only
  refine ⟨⟨(0, 12, 1, 0), (4, 7, 0, 10), by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, by norm_num, ?_, ?_, by decide +kernel, ?_, ?_,
    by norm_num⟩
  · refine fun idx => ⟨([[true],
      [false, false, true, false, false, true, false],
      [false, false, true],
      [false, true],
      [true, false, false, true, false],
      [false, true, false, false, true, false],
      [],
      [true, false, true, false, true, false, false, true, false],
      [false, false, true, false, true, false],
      [false, false, true, false, true, false, true, false],
      [true, false, true, false, true, false, true],
      [false, false, true, false, false, true],
      [true, false, false, true, false, false, true, false, true],
      [false, false, true, false, false, true, false, false],
      [true, false, true, false, false, true, false, true, false, false],
      [false, false, true, false, true, false, true, false, false],
      [false, true, false, true, false, true, false, false, true],
      [false, true, false, true],
      [true, false, true, false, true, false, false, true, false, true],
      [true, false, false, true, false, true, false, false],
      [false, true, false],
      [false, true, false, true, false, false, true, false, true, false],
      [true, false, true, false, true, false, false, true, false, false],
      [true, false, true, false, false, true, false, false, true],
      [true, false, true, false, false, true, false],
      [true, false, true, false, false, true],
      [false, false, true, false, true, false, false, true, false, true],
      [false, true, false, true, false, false],
      [true, false, false, true, false, false, true],
      [false, true, false, false],
      [false, true, false, true, false, false, true, false, true, false, true],
      [false, false, true, false, true, false, true],
      [false, false],
      [false, true, false, true, false, true, false, false],
      [false, true, false, false, true],
      [false, false, true, false, true, false, true, false, false, true, false],
      [true, false, true, false, true, false, false, true],
      [false, true, false, true, false, false, true, false, false],
      [false, true, false, true, false],
      [true, false, true],
      [false, true, false, false, true, false, false],
      [false, true, false, true, false, true, false],
      [true, false, true, false, true, false, false, true, false, true, false],
      [true, false, true, false, true, false, false, true, false, false, true],
      [false, false, true, false, true, false, true, false, true],
      [false],
      [false, false, true, false, true, false, true, false, false, true],
      [true, false, false, true, false, false],
      [false, true, false, true, false, true, false, true],
      [false, true, false, true, false, true, false, false, true, false],
      [false, false, true, false, true],
      [false, true, false, true, false, false, true, false, true, false, false],
      [true, false, false, true],
      [true, false, true, false],
      [false, true, false, true, false, true, false, false, true, false, true],
      [true, false, true, false, true, false, false],
      [true, false, true, false, false, true, false, false],
      [true, false, true, false, true, false],
      [true, false, false, true, false, true],
      [true, false, true, false, false, true, false, true, false, false, true],
      [false, true, false, true, false, false, true],
      [false, true, false, false, true, false, false, true],
      [true, false, true, false, true],
      [false, false, true, false, true, false, false, true, false, true, false],
      [false, true, false, true, false, false, true, false],
      [false, false, true, false, true, false, false],
      [true, false, true, false, false, true, false, true, false, true, false],
      [false, false, true, false],
      [true, false, true, false, true, false, true, false, false],
      [true, false, true, false, false, true, false, true],
      [false, false, true, false, false],
      [true, false, false, true, false, true, false],
      [true, false, true, false, true, false, true, false],
      [false, false, true, false, true, false, false, true, false],
      [true, false],
      [true, false, false],
      [false, false, true, false, true, false, false, true],
      [true, false, true, false, false, true, false, true, false],
      [true, false, true, false, false, true, false, true, false, true],
      [false, true, false, true, false, false, true, false, true],
      [false, true, false, true, false, false, true, false, true, false, false, true],
      [false, true, false, true, false, true],
      [true, false, true, false, false],
      [true, false, false, true, false, false, true, false]] : List (List Bool)).getD idx.1 [], ?_⟩
    revert idx
    decide +kernel
  · intro A e op hassoc hcomm hid x y z hx hy hz hxyz
    let _ : CommMonoid A :=
      { mul := op, one := e, mul_assoc := hassoc, one_mul := hid,
        mul_one := fun a => (hcomm a e).trans (hid a), mul_comm := hcomm }
    have hx2 : x ^ 2 = 1 := by
      simp only [pow_succ, pow_zero, one_mul]
      exact hx
    have hy3 : y ^ 3 = 1 := by
      simp only [pow_succ, pow_zero, one_mul]
      exact hy
    have hz7 : z ^ 7 = 1 := by
      simp only [pow_succ, pow_zero, one_mul]
      exact hz
    have hxyz2 : x * y * z = 1 := hxyz
    have x6 : x ^ 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hx2, one_pow]
    have y6 : y ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hy3, one_pow]
    have z6 : z ^ 6 = 1 := by
      have h := congrArg (· ^ 6) hxyz2
      simp only [mul_pow, x6, y6, one_mul, one_pow] at h
      exact h
    have z1 : z = 1 := by
      calc z = 1 * z := (one_mul z).symm
        _ = z ^ 6 * z := by rw [z6]
        _ = z ^ (6 + 1) := (pow_succ z 6).symm
        _ = 1 := hz7
    have xy : x * y = 1 := by
      rw [z1, mul_one] at hxyz2
      exact hxyz2
    have x1 : x = 1 := by
      calc x = x * x ^ 2 := by rw [hx2, mul_one]
        _ = x ^ 2 * x := mul_comm _ _
        _ = x ^ 3 := (pow_succ x 2).symm
        _ = x ^ 3 * y ^ 3 := by rw [hy3, mul_one]
        _ = (x * y) ^ 3 := (mul_pow x y 3).symm
        _ = 1 := by rw [xy, one_pow]
    have y1 : y = 1 := by
      rw [x1, one_mul] at xy
      exact xy
    exact ⟨x1, y1, z1⟩
  · intro pi s
    refine ⟨by ring, by ring, ?_⟩
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · intro v
    constructor
    · revert v
      decide +kernel
    · intro k h1 h2
      interval_cases k <;> (revert v; decide +kernel)
  · intro v
    refine ⟨([0, 3, 2, 1, 4, 7, 6, 5] : List ℕ).getD v.1 0, ?_⟩
    revert v
    decide +kernel

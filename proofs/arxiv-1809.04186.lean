import OMAStatements.S_arxiv_1809_04186
import Mathlib

/-!
The symmetrized Seifert matrix is `A = !![2n, 2m-1; 2m-1, 2k]`. Since `4nk - (2m-1)^2 = -1`
(from `nk = m(m-1)`), the claimed matrix is a right inverse of `A`, hence equals `A⁻¹`.
The linking form is then computed directly, and `k * linking / 2` factors as
`(kx - my)(kx - (m-1)y)`, which gives the zero set when `k ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_04186.main := by
  intro n m k h V A
  have hA : A = !![2 * n, 2 * m - 1; 2 * m - 1, 2 * k] := by
    ext i j
    fin_cases i <;> fin_cases j
    · show n + n = 2 * n
      ring
    · show m + (m - 1) = 2 * m - 1
      ring
    · show m - 1 + m = 2 * m - 1
      ring
    · show k + k = 2 * k
      ring
  have hB : -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] =
      !![-(2 * k), -(1 - 2 * m); -(1 - 2 * m), -(2 * n)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hinv : A⁻¹ = -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] := by
    apply Matrix.inv_eq_right_inv
    rw [hA, hB, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · show 2 * n * -(2 * k) + (2 * m - 1) * -(1 - 2 * m) = 1
      linear_combination (-4) * h
    · show 2 * n * -(1 - 2 * m) + (2 * m - 1) * -(2 * n) = 0
      ring
    · show (2 * m - 1) * -(2 * k) + 2 * k * -(1 - 2 * m) = 0
      ring
    · show (2 * m - 1) * -(1 - 2 * m) + 2 * k * -(2 * n) = 1
      linear_combination (-4) * h
  refine ⟨hinv, ?_⟩
  intro x y v linking
  have hl : linking = 2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) := by
    simp only [linking, v, hinv, hB]
    simp [Matrix.vecHead, Matrix.vecTail]
    ring
  refine ⟨hl, fun _ hk => ?_⟩
  rw [hl]
  have key : k * (2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2)) =
      2 * ((k * x - m * y) * (k * x - (m - 1) * y)) := by
    linear_combination (2 * y ^ 2) * h
  constructor
  · intro h0
    have h2 : 2 * ((k * x - m * y) * (k * x - (m - 1) * y)) = 0 := by
      rw [← key, h0, mul_zero]
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero) with h3 | h3
    · left
      linarith
    · right
      linarith
  · intro h3
    have h4 : (k * x - m * y) * (k * x - (m - 1) * y) = 0 := by
      rcases h3 with h3 | h3
      · rw [sub_eq_zero.2 h3, zero_mul]
      · rw [sub_eq_zero.2 h3, mul_zero]
    have h5 : k * (2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2)) = 0 := by
      rw [key, h4, mul_zero]
    exact (mul_eq_zero.1 h5).resolve_left hk

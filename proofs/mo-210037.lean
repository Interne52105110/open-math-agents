import OMAStatements.S_mo_210037
import Mathlib

/-!
The statement is false. Take `ε = 1`, `q = 1`, `a = 0`, `β = 0` and `X = Y = N`. Every phase is
`e 0 = 1`, so `S = N^2` while `major = (N - 1)^2`; their difference `2N - 1` is unbounded, while the
right-hand side is the constant `C`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210037.main) := by
  intro hmain
  obtain ⟨θ, hθ⟩ := hmain
  obtain ⟨C, _, hb⟩ := hθ 1 one_pos
  set N : ℕ := ⌈C⌉₊ + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈C⌉₊]
  have h : ‖OMA.S_mo_210037.S (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + 0) N N -
      OMA.S_mo_210037.major 0 1 0 N N‖ ≤
      C * ((1 : ℕ) : ℝ) ^ (θ + 1) * (1 + (N : ℝ) * (N : ℝ) ^ 3 * |(0 : ℝ)|) ^ θ :=
    hb N N hN1 hN1 0 1 one_pos (by simp) 0
  have hS : OMA.S_mo_210037.S (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + 0) N N = (N : ℂ) ^ 2 := by
    simp [OMA.S_mo_210037.S, OMA.S_mo_210037.e]
    ring
  have hM : OMA.S_mo_210037.major 0 1 0 N N = ((N : ℂ) - 1) ^ 2 := by
    simp [OMA.S_mo_210037.major, OMA.S_mo_210037.e]
    ring
  have hd : (N : ℂ) ^ 2 - ((N : ℂ) - 1) ^ 2 = ((2 * (N : ℝ) - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hS, hM, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
  simp at h
  have hc : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hN' : (N : ℝ) = ⌈C⌉₊ + 1 := by rw [hN]; push_cast; ring
  linarith

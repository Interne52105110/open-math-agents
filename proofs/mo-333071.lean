import OMAStatements.S_mo_333071
import Mathlib

/-!
The nonzero prefactor cancels. Each coordinate must vanish, and a half-integer shift cannot vanish.
-/

open OMA.S_mo_333071 in
theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  intro a b ha hb
  have aux (x y : ℝ) (m n : ℤ) : diracEig x y m n = 0 ↔
      (m : ℝ) + x = 0 ∧ (n : ℝ) + y = 0 := by
    unfold diracEig
    have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [mul_eq_zero, or_iff_right h, Complex.ext_iff]
    simp
  have shift (x : ℝ) (hx : x = 0 ∨ x = 1 / 2) (m : ℤ) (e : (m : ℝ) + x = 0) : x = 0 := by
    rcases hx with h | rfl
    · exact h
    · have hm : 2 * m = (-1 : ℤ) := by
        exact_mod_cast (show 2 * (m : ℝ) = -1 by linarith)
      omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, n, h⟩
    obtain ⟨u, v⟩ := (aux a b m n).mp h
    exact ⟨shift a ha m u, shift b hb n v⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 0, (aux _ _ _ _).mpr (by simp)⟩
  · intro m n
    simp [aux]

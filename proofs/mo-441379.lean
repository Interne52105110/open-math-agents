import OMAStatements.S_mo_441379
import Mathlib

/-!
Gallai's theorem in Mathlib (`Combinatorics.exists_mono_homothetic_copy`, a corollary of
Hales-Jewett) applied to the four corners of the unit square in `ℕ × ℕ` gives a monochromatic
homothetic copy `a • S + (x, y)` with `a > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, ⟨x, y⟩, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  have h1 := h (0, 0) (by simp)
  have h2 := h (1, 0) (by simp)
  have h3 := h (0, 1) (by simp)
  have h4 := h (1, 1) (by simp)
  have e1 : a • ((0 : ℕ), (0 : ℕ)) + (x, y) = (x, y) := Prod.ext (by simp) (by simp)
  have e2 : a • ((1 : ℕ), (0 : ℕ)) + (x, y) = (x + a, y) :=
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; omega)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; omega)
  have e3 : a • ((0 : ℕ), (1 : ℕ)) + (x, y) = (x, y + a) :=
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; omega)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; omega)
  have e4 : a • ((1 : ℕ), (1 : ℕ)) + (x, y) = (x + a, y + a) :=
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; omega)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; omega)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  exact ⟨x, y, a, ha, h1.trans h2.symm, h1.trans h3.symm, h1.trans h4.symm⟩

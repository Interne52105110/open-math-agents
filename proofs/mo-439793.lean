import OMAStatements.S_mo_439793
import Mathlib

/-!
Pairwise linear independence forces the four columns to be distinct, so the column map from
Fin 4 to the four vectors of the plane over ZMod 2 is a bijection and some column is zero.
A zero column is not linearly independent from any other column.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hinj : Function.Injective A.col := by
    intro i j hij
    by_contra hne
    have h := (hA i j hne).injective
    have h01 : (0 : Fin 2) = 1 := h (by simpa using hij)
    exact absurd h01 (by decide)
  have hsurj : Function.Surjective A.col :=
    ((Fintype.bijective_iff_injective_and_card A.col).mpr ⟨hinj, by simp⟩).surjective
  obtain ⟨i, hi⟩ := hsurj 0
  obtain ⟨j, hj⟩ := exists_ne i
  have h := (hA i j hj.symm).ne_zero 0
  simp [hi] at h

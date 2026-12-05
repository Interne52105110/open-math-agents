import OMAStatements.S_mo_34949
import Mathlib

/-!
The hypercube has no triangle. If `f 1` flips bit `i` of `f 0` and `f 2` flips bit `j` of `f 1`,
then `i ≠ j` and `f 2` differs from `f 0` at both `i` and `j`, while the third edge says that
`f 2` differs from `f 0` at the single coordinate `k`; so `k = i` and `k = j`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  rintro ⟨n, f, ⟨i, hi, h1⟩, ⟨j, hj, h2⟩, ⟨k, -, h3⟩⟩
  have hij : j ≠ i := by
    rintro rfl
    rw [h1, Function.update_self] at hj
    exact Bool.noConfusion hj
  have hj0 : f 0 j = false := by
    rw [h1, Function.update_of_ne hij] at hj
    exact hj
  have e1 : f 2 i = true := by
    rw [h2, Function.update_of_ne (Ne.symm hij), h1, Function.update_self]
  have e2 : f 2 j = true := by
    rw [h2, Function.update_self]
  have hki : k = i := by
    by_contra h
    rw [h3, Function.update_of_ne (Ne.symm h), hi] at e1
    exact Bool.noConfusion e1
  have hkj : k = j := by
    by_contra h
    rw [h3, Function.update_of_ne (Ne.symm h), hj0] at e2
    exact Bool.noConfusion e2
  exact hij (hkj.symm.trans hki)

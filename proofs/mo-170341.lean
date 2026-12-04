import OMAStatements.S_mo_170341
import Mathlib

/-!
In the second condition take `n = 1`, `m = 0`, `l = 1` and `k = C c`: the right-hand side
`rhs 1 0 * ev 1 1 0` does not depend on `c`, while the left-hand side is `ev 0 (C c) 1 = c` by the first
condition. Comparing `c = 1` and `c = 2` gives `1 = 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_170341.main) := by
  rintro ⟨ev, rhs, h1, h2⟩
  have hl : (1 : Polynomial ℂ).natDegree ≤ 1 := Polynomial.natDegree_one.le.trans zero_le_one
  have a := h2 1 0 1 (Polynomial.C 1) one_ne_zero hl (Polynomial.C_ne_zero.mpr one_ne_zero)
    (Polynomial.natDegree_C 1).le
  have b := h2 1 0 1 (Polynomial.C 2) one_ne_zero hl (Polynomial.C_ne_zero.mpr two_ne_zero)
    (Polynomial.natDegree_C 2).le
  have e : (1 : ℂ) ^ 1 = 2 ^ 1 :=
    ((h1 1 1 one_ne_zero).symm.trans a).trans ((h1 2 1 two_ne_zero).symm.trans b).symm
  norm_num at e

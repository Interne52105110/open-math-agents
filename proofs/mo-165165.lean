import OMAStatements.S_mo_165165
import Mathlib

/-!
Take d = 1, k = 1 and a = (0, 1). The component h 1 is homogeneous of degree 2 in one variable
with zero second derivative. Euler's identity for its first derivative P (homogeneous of degree 1)
gives P = X * P' = 0, and then Euler's identity for h 1 gives 2 • h 1 = X * P = 0. Evaluating at
the first coordinate vector gives 0 = 2, a contradiction.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro H
  obtain ⟨h, q, hhom, hlap, heval, -⟩ := H 1 1 one_pos ![0, 1] (by intro i; fin_cases i <;> simp)
  have hp : (h 1).IsHomogeneous 2 := hhom 1
  have hP : (pderiv 0 (h 1)).IsHomogeneous 1 := hp.pderiv (i := 0)
  have hl : pderiv 0 (pderiv 0 (h 1)) = 0 := by
    have := hlap 1
    rwa [Fin.sum_univ_one] at this
  have e1 := hP.sum_X_mul_pderiv
  rw [Fin.sum_univ_one, hl, mul_zero, one_smul] at e1
  have e2 := hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_one, ← e1, mul_zero] at e2
  have := congrArg (eval (Pi.single ⟨0, one_pos⟩ 1)) e2
  rw [map_zero, map_nsmul, heval 1] at this
  norm_num at this

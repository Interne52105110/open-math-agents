import OMAStatements.S_mo_145804
import Mathlib

/-!
For `1 < re s` the L-series of the arithmetic zeta function is the Riemann zeta function, and
its product with the L-series of the Moebius function is `1`. Both facts are in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145804.main := by
  intro s hs
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_one_div_of_mul_eq_one_right h1

import OMAStatements.S_mo_223840
import Mathlib

/-!
Entry `(m, l)` of `M i * M j` is the sum over `k` of `N i k m * N j l k`, and entry `(m, l)` of the
right-hand side is the sum over `k` of `N i j k * N k l m`. These agree by the associativity
hypothesis applied to `(i, j, l, m)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha M i j
  ext m l
  rw [Matrix.mul_apply, Matrix.sum_apply]
  calc ∑ k, M i m k * M j k l = ∑ k, N j l k * N i k m :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = ∑ k, N i j k * N k l m := (ha i j l m).symm
    _ = ∑ k, (N i j k • M k) m l :=
        Finset.sum_congr rfl fun k _ => (smul_eq_mul (N i j k) (N k l m)).symm

import OMAStatements.S_mo_35005
import Mathlib

/-!
Downward induction on `m` from `n + 1` to `1` gives the partial identity
`∑_{k=m}^{n} c_k F_k = y_m F_m + β_m y_{m+1} F_{m-1}`. For `m = n + 1` both sides vanish because
`y_{n+1} = y_{n+2} = 0`. For the step, add `c_m F_m` to the identity for `m + 1`, replace `c_m`
using the recurrence defining `y_m`, and replace `F_{m+1}` using the three-term recurrence.
The case `m = 1`, plus the term `c_0 F_0`, is the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  intro n x α β c F y hF h2 h1 hy
  have key : ∀ d m : ℕ, m + d = n + 1 → 1 ≤ m →
      ∑ k ∈ Finset.Ico m (n + 1), c k * F k x =
        y m * F m x + β m * y (m + 1) * F (m - 1) x := by
    intro d
    induction d with
    | zero =>
      intro m hm _
      have hm' : m = n + 1 := by omega
      subst hm'
      have h2' : y (n + 1 + 1) = 0 := h2
      rw [Finset.Ico_self, Finset.sum_empty, h1, h2']
      ring
    | succ d ih =>
      intro m hm hm1
      have hlt : m < n + 1 := by omega
      have e : y m = α m * y (m + 1) + β (m + 1) * y (m + 1 + 1) + c m := hy m hm1 (by omega)
      have f : F (m + 1) x = α m * F m x + β m * F (m - 1) x := hF m hm1
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (m + 1) (by omega) (by omega),
        Nat.add_sub_cancel]
      linear_combination y (m + 1) * f - F m x * e
  have k1 : ∑ k ∈ Finset.Ico 1 (n + 1), c k * F k x = y 1 * F 1 x + β 1 * y 2 * F 0 x :=
    key n 1 (by omega) le_rfl
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), zero_add, k1]
  ring

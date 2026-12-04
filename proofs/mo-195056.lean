import OMAStatements.S_mo_195056
import Mathlib

/-!
The statement is false as formalised: take `X = ℝ`, `n = 0`, `α = 0` and `β` the constant
cochain `1`. Then `cup α β = 0`, but `cup α γ = 0` for every `γ`, so `β = cup α γ` would give
`1 = 0` on any simplex.
-/

open OMA.S_mo_195056 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195056.main) := by
  intro h
  have hcup : cup (0 : Cochain ℝ 1) (fun _ => 1 : Cochain ℝ (1 + 0)) = 0 := by
    funext s
    show (0 : ℝ) * 1 = 0
    exact zero_mul 1
  obtain ⟨γ, hγ⟩ := h ℝ 0 (0 : Cochain ℝ 1) (fun _ => 1 : Cochain ℝ (1 + 0)) hcup
  have h1 := congrFun hγ (ContinuousMap.const _ 0)
  have h2 : (1 : ℝ) = 0 := h1.trans (zero_mul _)
  exact one_ne_zero h2

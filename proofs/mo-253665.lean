import OMAStatements.S_mo_253665
import Mathlib

/-!
Counterexample at `x = 0`: take `α = α' = 1`, `β = 0` and `β' = id`. The values at `0` agree, but
the bracket of `(α, β)` at `0` is `0` while that of `(α', β')` is `1 * 1 - 0 * 0 = 1`.
-/

open OMA.S_mo_253665 in
theorem OMA.solution : type_of% @OMA.S_mo_253665.main := by
  intro h
  have h1 := h (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun y => y) 0
    contDiff_const contDiff_const contDiff_const contDiff_id rfl rfl
  simp [tangentBracket] at h1

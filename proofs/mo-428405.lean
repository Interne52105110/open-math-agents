import OMAStatements.S_mo_428405
import Mathlib

/-!
Every identity arrow maps to an idempotent in a group, hence to one.
The identity arrows at two different points are distinct.
-/

open OMA.S_mo_428405 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428405.main) := by
  rintro ⟨F, hi, h⟩
  have he (p : Point) : F (M13Arrow.identity p) = 1 := by
    let a := M13Arrow.identity p
    have e : a.comp a rfl = a := by
      simp [a, M13Arrow.comp, M13Arrow.identity]
    have t := h a a rfl
    rw [e] at t
    exact mul_left_cancel (show F a * F a = F a * 1 by rw [← t, mul_one])
  have eq := hi ((he 0).trans (he 1).symm)
  exact (by decide : (0 : Point) ≠ 1) (congrArg M13Arrow.source eq)
import OMAStatements.S_mo_404972
import Mathlib

/-!
A finite product of copies of `R` is étale and finite over `R` (instances). The structure map
sends `r` to the constant function `r`, so it is injective, and the function with values `1` at
`true` and `0` at `false` is not in its image because `1 ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404972.main := by
  intro R _ _
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro a b h
    simpa using congrFun h true
  · intro hs
    obtain ⟨r, hr⟩ := hs (fun b => if b then 1 else 0)
    have h1 : r = 1 := by simpa using congrFun hr true
    have h0 : r = 0 := by simpa using congrFun hr false
    exact one_ne_zero (h1.symm.trans h0)

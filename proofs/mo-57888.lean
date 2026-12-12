import OMAStatements.S_mo_57888
import Mathlib

/-!
The Gram entry is the dot product of `star (U v_i)` with `U v_j`; since
`star (U v) = star v ᵥ* Uᴴ` and `Uᴴ * U = 1`, it equals `star v_i ⬝ᵥ v_j`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57888.main := by
  intro n k U v i j
  have h1 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  change dotProduct (star (Matrix.mulVec U.1 (v i))) (Matrix.mulVec U.1 (v j)) =
    dotProduct (star (v i)) (v j)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, h1, Matrix.vecMul_one]

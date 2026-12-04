import OMAStatements.S_mo_296443
import Mathlib

/-! An equivalence is injective, so every character would be invariant under the shear. The character
`z ↦ z.2.1` is not: at `z = ((1, 0), (0, 0))` it takes the value `0`, and `1` after the shear. -/

theorem OMA.solution : type_of% @OMA.S_mo_296443.main := by
  rintro ⟨e, he⟩
  have h := e.injective (he ((Int.castAddHom ℂ).comp
    ((AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd (ℤ × ℤ) (ℤ × ℤ)))))
  have h2 := DFunLike.congr_fun h (((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ)))
  change (((0 : ℤ) + 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) at h2
  norm_num at h2

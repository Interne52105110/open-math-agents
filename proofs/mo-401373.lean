import OMAStatements.S_mo_401373
import Mathlib

/-!
Convolution argument: in the convolution ring of linear endomorphisms of the bialgebra,
the hypotheses say `S₁ * id = 1` and `id * S₂ = 1`, hence
`S₁ = S₁ * (id * S₂) = (S₁ * id) * S₂ = S₂`.
-/

open WithConv in
theorem OMA.solution : type_of% @OMA.S_mo_401373.main := by
  intro R _ H _ _ S₁ S₂ h1 h2
  have e1 : (toConv S₁ * toConv (LinearMap.id : H →ₗ[R] H) : WithConv (H →ₗ[R] H)) = 1 :=
    congrArg toConv h1
  have e2 : (toConv (LinearMap.id : H →ₗ[R] H) * toConv S₂ : WithConv (H →ₗ[R] H)) = 1 :=
    congrArg toConv h2
  have key : (toConv S₁ : WithConv (H →ₗ[R] H)) = toConv S₂ := by
    calc (toConv S₁ : WithConv (H →ₗ[R] H))
        = toConv S₁ * (toConv LinearMap.id * toConv S₂) := by rw [e2, mul_one]
      _ = (toConv S₁ * toConv LinearMap.id) * toConv S₂ := (mul_assoc _ _ _).symm
      _ = toConv S₂ := by rw [e1, one_mul]
  exact toConv_injective key

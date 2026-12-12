import OMAStatements.S_mo_301936
import Mathlib

/-!
Conjugation is injective and preserves the identity.
After abelianization the conjugating elements cancel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change (MulAut.conj h) (θ x) = 1 ↔ θ x = 1
    exact ⟨fun hx => (MulAut.conj h).injective (hx.trans (map_one (MulAut.conj h)).symm),
      fun hx => by rw [hx, map_one]⟩
  · exact ⟨fun hi _ _ he => hi (congrArg (MulAut.conj h) he),
      fun hi _ _ he => hi ((MulAut.conj h).injective he)⟩
  · apply Abelianization.hom_ext
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply, Abelianization.map_of]
    change Abelianization.of (h * θ x * h⁻¹) = Abelianization.of (θ x)
    rw [map_mul, map_mul, map_inv, mul_comm _ (Abelianization.of (θ x)),
      mul_assoc, mul_inv_cancel, mul_one]
  · intro K _ ρ x
    change ρ (h * θ x * h⁻¹) = _
    rw [map_mul, map_mul, map_inv]
  · intro g
    apply MonoidHom.ext
    intro x
    change θ (g * x * g⁻¹) = θ g * θ x * (θ g)⁻¹
    rw [map_mul, map_mul, map_inv]

import OMAStatements.S_mo_487506
import Mathlib

/-!
Every claim is a direct computation: unfold `conjHom`, `presheafConj`, `restrictPresheafHom`,
`isNatIsoBH` and `isPrestackMor2`, push the restriction homomorphisms through products and
inverses (`map_mul`, `map_inv`, `map_one`), use the composition law of the restrictions and
the identity law of the base category, and finish with group normalisation.
-/

open OMA.S_mo_487506 in
theorem OMA.solution : type_of% @OMA.S_mo_487506.main := by
  refine ⟨?_, ?_⟩
  · intro H G _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro φ
      ext h
      show (1 : G) * φ h * (1 : G)⁻¹ = φ h
      group
    · intro g₁ g₂ φ
      ext h
      show g₁ * g₂ * φ h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * φ h * g₂⁻¹) * g₁⁻¹
      group
    · intro φ₁ φ₂ g
      constructor
      · intro hg
        ext h
        show g * φ₁ h * g⁻¹ = φ₂ h
        rw [hg h]
        group
      · intro hg h
        subst hg
        show g * φ₁ h = g * φ₁ h * g⁻¹ * g
        group
    · intro φ h
      show 1 * φ h = φ h * 1
      group
    · intro φ₁ φ₂ φ₃ g₁ g₂ h₁ h₂ h
      show g₂ * g₁ * φ₁ h = φ₃ h * (g₂ * g₁)
      calc g₂ * g₁ * φ₁ h = g₂ * (g₁ * φ₁ h) := mul_assoc _ _ _
        _ = g₂ * (φ₂ h * g₁) := by rw [h₁ h]
        _ = (g₂ * φ₂ h) * g₁ := (mul_assoc _ _ _).symm
        _ = φ₃ h * g₂ * g₁ := by rw [h₂ h]
        _ = φ₃ h * (g₂ * g₁) := mul_assoc _ _ _
    · intro φ₁ φ₂ g hg h
      show g⁻¹ * φ₂ h = φ₁ h * g⁻¹
      have e : φ₂ h = g * φ₁ h * g⁻¹ := by
        rw [hg h]
        group
      rw [e]
      group
  · intro Obj Mor idM comp idc H G _ _ resH resG rid rcomp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T g Φ hΦ U V f u h
      show resG V U u (resG U T f g * Φ U f h * (resG U T f g)⁻¹) =
        resG V T (comp V U T f u) g * Φ V (comp V U T f u) (resH V U u h) *
          (resG V T (comp V U T f u) g)⁻¹
      rw [map_mul, map_mul, map_inv, rcomp, hΦ]
    · intro T Φ
      funext U f
      ext h
      show resG U T f 1 * Φ U f h * (resG U T f 1)⁻¹ = Φ U f h
      rw [map_one]
      group
    · intro T g₁ g₂ Φ
      funext U f
      ext h
      show resG U T f (g₁ * g₂) * Φ U f h * (resG U T f (g₁ * g₂))⁻¹ =
        resG U T f g₁ * (resG U T f g₂ * Φ U f h * (resG U T f g₂)⁻¹) * (resG U T f g₁)⁻¹
      rw [map_mul]
      group
    · intro T T' v g Φ
      funext U f
      show conjHom (resG U T (comp U T' T v f) g) (Φ U (comp U T' T v f)) =
        conjHom (resG U T' f (resG T' T v g)) (Φ U (comp U T' T v f))
      rw [rcomp]
    · intro T Φ₁ Φ₂
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g hg
        refine ⟨?_, ?_⟩
        · intro U V f u
          exact rcomp V U T f u g
        · intro U f h
          subst hg
          show resG U T f g * Φ₁ U f h =
            resG U T f g * Φ₁ U f h * (resG U T f g)⁻¹ * resG U T f g
          group
      · intro η hη
        obtain ⟨hnat, hiso⟩ := hη
        funext U f
        ext h
        have e : resG U T f (η T (idM T)) = η U f := by
          rw [hnat T U (idM T) f, idc]
        show resG U T f (η T (idM T)) * Φ₁ U f h * (resG U T f (η T (idM T)))⁻¹ = Φ₂ U f h
        rw [e, hiso U f h]
        group
      · intro g
        exact rid T g
      · intro η hη U f
        rw [hη.1 T U (idM T) f, idc]
    · intro T Φ₁ Φ₂ Φ₃ η₁ η₂ h₁ h₂
      refine ⟨?_, ?_⟩
      · intro U V f u
        show resG V U u (η₂ U f * η₁ U f) =
          η₂ V (comp V U T f u) * η₁ V (comp V U T f u)
        rw [map_mul, h₁.1, h₂.1]
      · intro U f h
        show η₂ U f * η₁ U f * Φ₁ U f h = Φ₃ U f h * (η₂ U f * η₁ U f)
        calc η₂ U f * η₁ U f * Φ₁ U f h = η₂ U f * (η₁ U f * Φ₁ U f h) := mul_assoc _ _ _
          _ = η₂ U f * (Φ₂ U f h * η₁ U f) := by rw [h₁.2 U f h]
          _ = (η₂ U f * Φ₂ U f h) * η₁ U f := (mul_assoc _ _ _).symm
          _ = Φ₃ U f h * η₂ U f * η₁ U f := by rw [h₂.2 U f h]
          _ = Φ₃ U f h * (η₂ U f * η₁ U f) := mul_assoc _ _ _

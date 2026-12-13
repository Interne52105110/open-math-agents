import OMAStatements.S_mo_439157
import Mathlib

/-!
The two trivial successive quotients force every element into the smaller submodule. The differential has zero image, so its quotient map is bijective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439157.main := by
  constructor
  · intro F _ I h
    exact (Ideal.eq_bot_or_top I).resolve_left h
  · intro H A B C D _ _ _ _ _ P Q _ d e f g hB hC hD
    have mem (x : H) : x ∈ Q := by
      have hx : x ∈ P := (Submodule.Quotient.mk_eq_zero P).mp
        (e.injective ((hD.elim _ 0).trans (map_zero e).symm))
      exact (Submodule.Quotient.mk_eq_zero (Q.comap P.subtype)).mp
        (show Submodule.Quotient.mk (⟨x, hx⟩ : P) = 0 from
          f.injective ((hC.elim _ 0).trans (map_zero f).symm))
    have hi : Function.Injective (LinearMap.range d).mkQ := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mp hx
      rw [hB.elim y 0, map_zero]
    have hs : Function.Bijective Q.subtype :=
      ⟨Subtype.val_injective, fun x => ⟨⟨x, mem x⟩, rfl⟩⟩
    exact hs.comp (g.bijective.comp ⟨hi, (LinearMap.range d).mkQ_surjective⟩)

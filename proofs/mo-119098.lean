import OMAStatements.S_mo_119098
import Mathlib

/-!
Apply the localization universal property twice. For the second map,
regular elements become units after composing with the target localization.
-/

theorem OMA.solution : type_of% @OMA.S_mo_119098.main := by
  have lift {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
      (hf : ∀ x ∈ nonZeroDivisors R, IsUnit (f x)) :
      ∃! g : Localization (nonZeroDivisors R) →+* S,
        g.comp (algebraMap R (Localization (nonZeroDivisors R))) = f := by
    have hu : ∀ x : nonZeroDivisors R, IsUnit (f x) := fun x => hf _ x.property
    refine ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu, ?_⟩
    intro g hg
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    exact hg.trans (IsLocalization.lift_comp hu).symm
  refine ⟨@lift, ?_⟩
  intro R S _ _ f hf
  apply lift ((algebraMap S (Localization (nonZeroDivisors S))).comp f)
  intro x hx
  exact IsLocalization.map_units (Localization (nonZeroDivisors S))
    (⟨f x, hf x hx⟩ : nonZeroDivisors S)

import OMAStatements.S_mo_77153
import Mathlib

/-!
The statement is false: take A = B = ZMod 4. It is a local Artinian ring, hence adically
complete for its maximal ideal, hence Henselian. But 2 is nilpotent, so 2 = 0 in the quotient
by the nilradical, and any ring hom s from that quotient to ZMod 4 would give 2 = s 2 = s 0 = 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro H
  have hL : IsLocalRing (ZMod 4) := by
    have : Fact (1 < 4) := ⟨by norm_num⟩
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    have key : ∀ a : ZMod 4, a * a = 1 ∨ (1 - a) * (1 - a) = 1 := by decide
    intro a
    rcases key a with h | h
    · exact Or.inl (IsUnit.of_mul_eq_one _ h)
    · exact Or.inr (IsUnit.of_mul_eq_one _ h)
  have : IsArtinianRing (ZMod 4) := isArtinian_of_finite
  have hH : HenselianLocalRing (ZMod 4) :=
    { toIsLocalRing := hL
      is_henselian := fun f hf a₀ h₁ h₂ => HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _) }
  obtain ⟨s, -⟩ := H (ZMod 4) (ZMod 4)
  have h0 : Ideal.Quotient.mk (nilradical (ZMod 4)) 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, by decide⟩)
  have e : s (Ideal.Quotient.mk (nilradical (ZMod 4)) 2) = 2 := by
    rw [map_ofNat, map_ofNat]
  rw [h0, map_zero] at e
  exact absurd e (by decide)

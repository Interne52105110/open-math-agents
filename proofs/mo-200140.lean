import OMAStatements.S_mo_200140
import Mathlib

/-!
An integral fraction lies in the image of the integrally closed base.
Faithful flatness preserves properness after multiplying by the whole module.
-/

theorem OMA.solution : type_of% @OMA.S_mo_200140.main := by
  constructor
  · intro A K _ _ _ _ _ _ B h hi
    apply h
    apply eq_bot_iff.mpr
    intro x hx
    have hx' := hi.isIntegral (⟨x, hx⟩ : B)
    exact (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K)).mp (hx'.map B.val)
  · intro A B _ _ _ P hp he hf
    apply ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hf).2 P hp
    rw [Ideal.smul_top_eq_map, he]
    rfl

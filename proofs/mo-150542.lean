import OMAStatements.S_mo_150542
import Mathlib

/-!
Expand the polynomial identities. Under inversion, isolate powers of the
parameter in numerator and denominator before cancelling them.
-/

open OMA.S_mo_150542 in
theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r
    unfold icoT icoH icoF
    ring
  · intro K _ r h
    unfold icoJ
    field_simp
    unfold icoT icoH icoF
    ring
  · intro K _ r hr
    constructor
    · rw [inv_neg, inv_inv]
      ring
    intro h
    have a : icoF (-r⁻¹) = icoF r / r^12 := by
      unfold icoF
      field_simp
      ring
    have b : icoH (-r⁻¹) = icoH r / r^20 := by
      unfold icoH
      field_simp
      ring
    refine ⟨by rw [a]; exact div_ne_zero h (pow_ne_zero _ hr), ?_⟩
    unfold icoJ
    rw [a,b]
    field_simp
  · intro R _ r
    unfold octH octT octF
    ring
  · intro K _ r h
    constructor
    · unfold octJ
      field_simp
      unfold octH octT octF
      ring
    intro hr
    have a : octF r⁻¹ = -octF r / r^6 := by
      unfold octF
      field_simp
      ring
    have b : octH r⁻¹ = octH r / r^8 := by
      unfold octH
      field_simp
      ring
    refine ⟨a.symm ▸ div_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero _ hr), ?_⟩
    unfold octJ
    rw [a,b, show (-octF r / r^6)^4 = (octF r / r^6)^4 by ring]
    field_simp
  · intros
    ring
  · intro K _ x hx h1
    have h := sub_ne_zero.mpr h1
    unfold lamJ
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      ring
    · rw [show 1-x-1 = -x by ring, show 1-x = -(x-1) by ring]
      field_simp
      ring
    · rw [show x⁻¹-1 = -(x-1)/x by field_simp; ring]
      field_simp
      ring

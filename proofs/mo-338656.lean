import OMAStatements.S_mo_338656
import Mathlib

/-!
The generating differences vanish in the quotient. A map that kills
them kills their span, so it descends uniquely by surjectivity.
-/

open OMA.S_mo_338656 in
theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  let I := coinvariantIdeal G R
  have h (g : G) (r : R) : Ideal.Quotient.mk I (g • r) = Ideal.Quotient.mk I r := by
    symm
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨g, r, rfl⟩
  refine ⟨h, ?_⟩
  intro S _ φ
  constructor
  · intro p
    have hi : I ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨g, r, rfl⟩
      change φ (r - g • r) = 0
      rw [map_sub, p, sub_self]
    refine ⟨Ideal.Quotient.lift I φ (fun _ hx => hi hx), rfl, ?_⟩
    intro ψ e
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun e r
  · rintro ⟨ψ, e, _⟩ g r
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, h]

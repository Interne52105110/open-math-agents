import OMAStatements.S_mo_7106
import Mathlib

/-!
Use the strict inverse function theorem at each point, differentiate the local inverse, and translate by a nonzero period.
-/

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  have hl : IsLocalHomeomorph Complex.exp := by
    intro w
    have h := (Complex.hasStrictDerivAt_exp w).hasStrictFDerivAt_equiv (Complex.exp_ne_zero w)
    exact ⟨h.toOpenPartialHomeomorph Complex.exp, h.mem_toOpenPartialHomeomorph_source, rfl⟩
  refine ⟨hl, ?_, ?_⟩
  · intro w
    obtain ⟨e, hw, he⟩ := hl w
    refine ⟨e.target, e.symm, e.open_target, by rw [he]; exact e.map_source hw, ?_, ?_, ?_⟩
    · rw [he, e.left_inv hw]
    · intro z hz
      rw [he, e.right_inv hz]
    intro z hz
    have eq : Complex.exp (e.symm z) = z := by rw [he, e.right_inv hz]
    have hn : z ≠ 0 := eq ▸ Complex.exp_ne_zero (e.symm z)
    have hd := Complex.hasDerivAt_exp (e.symm z)
    rw [eq, he] at hd
    have h := e.hasDerivAt_symm hz hn hd
    exact ⟨h, by rw [h.deriv, mul_inv_cancel₀ hn]⟩
  intro w
  refine ⟨w + 2 * Real.pi * Complex.I, ?_, Complex.exp_periodic w⟩
  intro he
  exact (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (add_left_cancel (he.trans (add_zero w).symm))

import OMAStatements.S_mo_403687
import Mathlib

/-! The lines spanned by `x` and by `y` are both isomorphic to `K`, by `t ↦ t • x` and `t ↦ t • y`.
The resulting isomorphism between the two lines sends `x` to `y` and extends to a linear automorphism
of the finite-dimensional space. -/

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton K V x hx).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton K V y hy))
  have e1 : (LinearEquiv.toSpanNonzeroSingleton K V x hx).symm
      ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have h := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  rw [LinearEquiv.trans_apply, e1, LinearEquiv.toSpanNonzeroSingleton_one] at h
  exact ⟨g, h.symm⟩

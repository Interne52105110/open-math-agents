import OMAStatements.S_mo_434375
import Mathlib

/-!
A is the translation action of V on itself (one free orbit, one character), B is the action
x + (g.1 + g.2, 0) (two orbits with stabiliser of order 2, four basis elements). Restricted to
each factor the two actions are conjugate (identity, resp. the swap of coordinates), but the
ranks 1 and 4 of the K0 groups differ, so these groups are not isomorphic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434375.main := by
  have hA : Module.finrank ℤ (OMA.S_mo_434375.K0
      ⟨fun g x => g + x, by decide, by decide⟩) = 1 := by
    show Module.finrank ℤ (↥(OMA.S_mo_434375.basis _) → ℤ) = 1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    decide +kernel
  have hB : Module.finrank ℤ (OMA.S_mo_434375.K0
      ⟨fun g x => x + (g.1 + g.2, 0), by decide, by decide⟩) = 4 := by
    show Module.finrank ℤ (↥(OMA.S_mo_434375.basis _) → ℤ) = 4
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    decide +kernel
  refine ⟨_, _, ⟨Equiv.refl _, by decide⟩, ⟨Equiv.prodComm _ _, by decide⟩, hA, hB, ?_⟩
  rintro ⟨e⟩
  have h := e.toIntLinearEquiv.finrank_eq
  rw [hA, hB] at h
  omega

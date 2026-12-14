import OMAStatements.S_mo_48572
import Mathlib

/-!
Apply the Gamma assumption to the full diffuse algebra.
Its central unitary is scalar, and trace zero forces that scalar to vanish.
-/

open OMA.S_mo_48572 in
theorem OMA.solution : type_of% @OMA.S_mo_48572.main := by
  intro H _ _ _ M τ h hγ
  obtain ⟨u, hu, he, _, ht, _⟩ := hγ M le_rfl h.2.1 ∅ 1 one_pos
  obtain ⟨z, rfl⟩ := h.1 u hu.2
  rw [map_smul, h.2.2.normalized, smul_eq_mul, mul_one] at ht
  subst z
  rw [zero_smul, mul_zero] at he
  have hc := congrArg τ he
  rw [map_zero, h.2.2.normalized] at hc
  exact (zero_ne_one hc).elim

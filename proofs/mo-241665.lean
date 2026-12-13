import OMAStatements.S_mo_241665
import Mathlib

/-!
Use a finite basis over the PID of integers and take its coordinate map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  obtain ⟨d, b⟩ : Σ d, Module.Basis (Fin d) ℤ M := Module.basisOfFiniteTypeTorsionFree'
  exact ⟨d, ⟨b.equivFun.toAddEquiv⟩⟩

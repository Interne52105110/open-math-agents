import OMAStatements.S_mo_308575
import Mathlib

/-!
Each part is a Mathlib fact: the first terms of both series are the commutator subgroup,
the commutator subgroup is characteristic, and the abelianization is by definition the
quotient by the commutator subgroup.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308575.main := by
  intro G _
  refine ⟨Subgroup.top_lowerCentralSeries_one, derivedSeries_one G, inferInstance, ?_,
    ⟨MulEquiv.refl _⟩⟩
  intro x y
  exact mul_comm (G := Abelianization G) x y

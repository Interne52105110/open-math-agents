import OMAStatements.S_mo_227829
import Mathlib

/-!
The statement is false: take the free group on `ℝ` with the discrete topology. It is a
metrizable, locally compact topological group. In a discrete space a dense set is the whole space,
so the group would be a countable union of countable subgroups, hence countable; but it contains
a copy of `ℝ` through the injective map `FreeGroup.of`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) := by
  intro h
  let _ : TopologicalSpace (FreeGroup ℝ) := ⊥
  have : DiscreteTopology (FreeGroup ℝ) := ⟨rfl⟩
  obtain ⟨H, -, hc, -, -, hd⟩ := h (FreeGroup ℝ)
  rw [dense_discrete] at hd
  have hu : (Set.univ : Set (FreeGroup ℝ)).Countable := hd ▸ Set.countable_iUnion hc
  have : Countable (FreeGroup ℝ) := Set.countable_univ_iff.mp hu
  have : Countable ℝ := FreeGroup.of_injective.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

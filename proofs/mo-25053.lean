import OMAStatements.S_mo_25053

/-!
The statement is false: take `a = b = 0`, so that `a - b = 0` is rational. Then `T f = f` for
every `f`, all iterates `T^[n] f` are equal to `f`, and they converge at every point.
-/

open MeasureTheory Filter Topology
open OMA.S_mo_25053

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro H
  obtain ⟨f, -, hf⟩ := H 1 le_rfl 0 0 ⟨0, by
    rw [sub_zero, Rat.cast_zero]
    rfl⟩
  apply hf
  have hT : T 0 0 f = f := by
    funext x
    show (f (x + 0) + f (x + 0)) / 2 = f x
    rw [add_zero]
    ring
  refine Filter.Eventually.of_forall fun x => ⟨f x, ?_⟩
  have h : ∀ n : ℕ, (T 0 0)^[n] f x = f x := fun n => by rw [Function.iterate_fixed hT]
  simp only [h]
  exact tendsto_const_nhds

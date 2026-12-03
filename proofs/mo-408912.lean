import OMAStatements.S_mo_408912
import Mathlib

/-!
The measurable sets of the σ-algebra are by definition the evaluations of codes: the empty set,
complements and countable unions are coded by `openSet`, `complement` and `union`. Open sets and
Minkowski sums are coded by `openSet` and `add`, and every code evaluates to a set measurable for any
σ-algebra containing the open sets and closed under sums, by induction on the code.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408912.main := by
  intro A _ _
  let m : MeasurableSpace A :=
    { MeasurableSet' := fun s => ∃ c : OMA.S_mo_408912.SumCode A, c.eval = s
      measurableSet_empty := ⟨.openSet ∅ isOpen_empty, rfl⟩
      measurableSet_compl := fun s ⟨c, hc⟩ => ⟨.complement c, by rw [← hc]; rfl⟩
      measurableSet_iUnion := fun f hf => by
        choose c hc using hf
        exact ⟨.union c, by simp only [OMA.S_mo_408912.SumCode.eval, hc]⟩ }
  refine ⟨m, fun s => Iff.rfl, ⟨fun s hs => ⟨.openSet s hs, rfl⟩, ?_⟩, ?_⟩
  · rintro s t ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨.add c d, rfl⟩
  · intro n hn s hs
    obtain ⟨c, rfl⟩ := hs
    induction c with
    | openSet s h => exact hn.1 s h
    | complement c ih => exact ih.compl
    | union c ih => exact MeasurableSet.iUnion ih
    | add c d ihc ihd => exact hn.2 _ _ ihc ihd

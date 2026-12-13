import OMAStatements.S_mo_352170
import Mathlib

/-!
Iterating a strictly larger successor from any point creates a forbidden chain.
-/

open OMA.S_mo_352170 in
theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T _ hp hn
  choose f hf using hp
  have empty (x : T) : False := by
    apply hn
    refine ⟨fun n => f^[n] x, strictMono_nat_of_lt_succ fun n => ?_⟩
    rw [Function.iterate_succ_apply']
    exact hf _
  have bad (U : ℕ → Set T) (h : IsValidPlay U) : False := by
    obtain ⟨x, _⟩ := (h.1 0).2
    exact empty x
  exact ⟨fun _ _ ⟨x, _⟩ => (empty x).elim, fun U h => (bad U h).elim,
    fun U h => (bad U h).elim⟩

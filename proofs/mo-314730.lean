import OMAStatements.S_mo_314730
import Mathlib

/-!
Slide generators across both factors to get centrality.
Evaluate the action at a single vector to separate the four elements.
-/

open OMA.S_mo_314730 in
theorem OMA.solution : type_of% @OMA.S_mo_314730.main := by
  intro G _ e t ρ assoc central h0 hu hd he hm ht
  have hc : ∀ y, hyp t * y = y * hyp t := by
    apply central
    intro i
    refine Fin.cases h0 (fun j => ?_) i
    unfold hyp
    rw [assoc, ← hd j, ← assoc, ← hu j, assoc]
  let v : V := (1,1,0,0)
  have hh : ρ (hyp t) v = (-1,-1,0,0) := by
    simp only [hyp, up, down, hm, ht]
    rfl
  have hg : ρ (t 0) v = (2,1,0,0) := ht _ _
  have hb : ρ (hyp t * t 0) v = (-2,-1,0,0) := by
    rw [hc, hm, hh, ht]
    rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, he] at hh
    exact (by unfold v; decide : v ≠ (-1,-1,0,0)) hh
  · intro h
    rw [h, he] at hg
    exact (by unfold v; decide : v ≠ (2,1,0,0)) hg
  · intro h
    rw [h, he] at hb
    exact (by unfold v; decide : v ≠ (-2,-1,0,0)) hb
  · intro h
    rw [h, hg] at hh
    contradiction
  · intro h
    rw [← h, hh] at hb
    contradiction
  · intro h
    rw [← h, hg] at hb
    contradiction
  · intro C tw act inj cancel eq mul x
    have fix (y) : act (hyp t) y = y :=
      inj _ _ (cancel _ _ _ ((eq _ _).trans (hc _)))
    rw [mul, fix, fix]
    simp

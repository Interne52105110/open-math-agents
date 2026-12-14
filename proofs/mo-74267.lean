import OMAStatements.S_mo_74267
import Mathlib

/-!
The zero coefficient has zero weak derivatives. The constant solution
with value two fails to map even the center into the disk.
-/

open OMA.S_mo_74267 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro h
  have hz : (0 : ℂ) ∈ disk := by simp [disk]
  have hw : ∀ v, WeakDerivative (fun _ => 0) (fun _ => 0) v := by
    intro v φ _ _ _
    simp
  have hs : Sobolev 3 (fun _ => 0) :=
    ⟨MeasureTheory.MemLp.zero, _, _, MeasureTheory.MemLp.zero,
      MeasureTheory.MemLp.zero, hw 1, hw Complex.I⟩
  have hf : SolvesBeltrami (fun _ => 0) (fun _ => 2) := by
    intro z _
    exact ⟨differentiableAt_const _, by simp⟩
  have hm := (h 3 (by norm_num) _ (fun _ _ => hz) hs
    (fun _ _ => analyticAt_const) _ hf).1.1 hz
  change (2 : ℂ) ∈ disk at hm
  norm_num [disk] at hm

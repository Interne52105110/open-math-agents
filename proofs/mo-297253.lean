import OMAStatements.S_mo_297253
import Mathlib

/-!
The statement is false: the exceptional class `E = (0, 1)` is effective and nonzero, satisfies
the modelled Hard Lefschetz condition (multiplication by `E · E = -1` is bijective), but
`E · E = -1` is not positive.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297253.main) := by
  intro h
  have hE : OMA.S_mo_297253.IsEffective ((0 : ℝ), (1 : ℝ)) :=
    ⟨0, 1, le_refl _, zero_le_one, by simp⟩
  have hne : ((0 : ℝ), (1 : ℝ)) ≠ (0, 0) := by simp
  have h1 : OMA.S_mo_297253.cupDeg2 ((0 : ℝ), (1 : ℝ)) = fun c => -c := by
    funext c
    simp [OMA.S_mo_297253.cupDeg2, OMA.S_mo_297253.inter]
  have hHL : OMA.S_mo_297253.SatisfiesHardLefschetz ((0 : ℝ), (1 : ℝ)) := by
    refine ⟨Function.bijective_id, ?_⟩
    rw [h1]
    exact neg_involutive.bijective
  have := (h _ hE hne hHL).1
  norm_num [OMA.S_mo_297253.inter] at this

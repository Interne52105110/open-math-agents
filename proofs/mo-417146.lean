import OMAStatements.S_mo_417146
import Mathlib

/-!
The pointwise family is a closed subset of a compact product of intervals. Uniform Lipschitz control gives equicontinuity, so apply Arzelà–Ascoli.
-/

open OMA.S_mo_417146 in
theorem OMA.solution : type_of% @OMA.S_mo_417146.main := by
  intro n L
  let X := ↥(unitCube n)
  let S := {f : C(X, ℝ) | (∀ x, |f x| ≤ L) ∧ LipschitzWith L f}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have e : ContinuousMap.toFun '' S =
        (Set.pi Set.univ (fun _ : X => Set.Icc (-(L : ℝ)) L)) ∩
        {f : X → ℝ | LipschitzWith L f} := by
      ext f
      constructor
      · rintro ⟨g, ⟨h, hg⟩, rfl⟩
        exact ⟨fun x _ => abs_le.mp (h x), hg⟩
      · rintro ⟨h, hf⟩
        exact ⟨⟨f, hf.continuous⟩, ⟨fun x => abs_le.mpr (h x trivial), hf⟩, rfl⟩
    rw [e]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · exact (LipschitzWith.uniformEquicontinuous _ L (fun f : S => f.property.2)).equicontinuous

import OMAStatements.S_mo_151069
import Mathlib

/-!
Connectedness forces the sign map to be constant.
A diagonal matrix with just one negative entry has negative determinant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151069.main := by
  intro G _ _ _ m hm s _ _ hc ho
  have hs : ∀ g, s g = 1 := fun g =>
    (PreconnectedSpace.constant (inferInstance : PreconnectedSpace G) hc (x := g) (y := 1)).trans ho
  let i : Fin m := ⟨0, hm⟩
  let A := Matrix.diagonal (fun j : Fin m => if j = i then (-1 : ℝ) else 1)
  have hd : A.det = -1 := by simp [A, Matrix.det_diagonal]
  let U := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hd]; norm_num)
  refine ⟨hs, ⟨U, hd⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h := hf U (show A.det < 0 by rw [hd]; norm_num)
  rw [hs] at h
  have he := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at he

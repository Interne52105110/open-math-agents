import OMAStatements.S_mo_458927
import Mathlib

/-!
Take both inclusions to be the whole line, the solutions `0` and `id`, both starting at `0`.
All the distances fed to the modulus vanish, so the bound forces `dist 0 1 ≤ 0` at time `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, h⟩
  have h1 := h (fun _ _ => Set.univ) (fun _ _ => Set.univ) Set.univ Set.univ (fun _ => 0) id
    ⟨Set.mem_univ _, fun _ _ => ⟨differentiableAt_const _, Set.mem_univ _⟩⟩
    ⟨Set.mem_univ _, fun _ _ => ⟨differentiableAt_id, Set.mem_univ _⟩⟩
    1 0 zero_le_one le_rfl (fun _ _ => Metric.hausdorffDist_self_zero.le)
  have e : dist ((fun _ : ℝ => (0 : ℝ)) 0) (id (0 : ℝ)) = 0 := by simp
  rw [e, Metric.hausdorffDist_self_zero, h0 1 zero_le_one] at h1
  norm_num at h1

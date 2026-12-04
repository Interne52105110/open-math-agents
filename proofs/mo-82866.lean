import OMAStatements.S_mo_82866
import Mathlib

/-!
The map `s b = -(b (0, 1)) • dx + (b (1, 0)) • dy` satisfies `a ∧ s b = ⟨a, b⟩`: both sides are
`a (1, 0) * b (1, 0) + a (0, 1) * b (0, 1)`. If some product star had `s dy = dx`, then taking
`a = b = dy` would give `dy ∧ dx = ⟨dy, dy⟩`, that is `-1 = 1`.
-/

open OMA.S_mo_82866 in
theorem OMA.solution : type_of% @OMA.S_mo_82866.main := by
  refine ⟨⟨fun b => (-(b (0, 1))) • dx + (b (1, 0)) • dy, ?_⟩, ?_⟩
  · intro a b
    simp only [wedge, pairing, dx, dy, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  · intro s hs heq
    have h1 := hs dy dy
    rw [heq] at h1
    simp only [wedge, pairing, dx, dy, LinearMap.fst_apply, LinearMap.snd_apply] at h1
    norm_num at h1

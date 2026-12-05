import OMAStatements.S_mo_427978
import Mathlib

/-!
By the intermediate value theorem each value `c i` is attained on `[0,1]`; choose such a point.
Monotonicity of `f` forces the chosen points to be strictly ordered as the values are.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hex : ∀ i, ∃ x ∈ Set.Icc (0:ℝ) 1, f x = c i := fun i =>
    intermediate_value_Icc zero_le_one hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha hfa using hex
  refine ⟨a, fun i => ⟨ha i, hfa i⟩, fun i j hij => ?_⟩
  by_contra h
  rw [not_lt] at h
  have h1 := hm (ha j) (ha i) h
  rw [hfa i, hfa j] at h1
  exact absurd (hc hij) (not_lt.mpr h1)

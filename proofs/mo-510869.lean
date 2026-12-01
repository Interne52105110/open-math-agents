import OMAStatements.S_mo_510869

/-!
Take `x = -2`, `y = 2`, `z = -1`: both sides are `0`, the product is `4 = 2 ^ 2`, the numbers `-2`
and `-1` are negative and `2` is not a rational square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-2, 2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · intro h
    have h1 := h.nonneg
    norm_num at h1
  · have h2 : ¬ IsSquare (2 : ℕ) := by decide +kernel
    intro h
    exact h2 (Rat.isSquare_natCast_iff.mp (by exact_mod_cast h))
  · intro h
    have h1 := h.nonneg
    norm_num at h1

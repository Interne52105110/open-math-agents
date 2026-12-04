import OMAStatements.S_mo_349741
import Mathlib

/-!
If such a ring map `f` existed, then applying the intertwining relation to `b` would give
`f a * y = x * y + z`. Evaluating both sides at the point whose only nonzero coordinate is the
third one (so `y ↦ 0`, `z ↦ 1`) gives `0 = 1` in `ZMod 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349741.main := by
  intro n hn a b x y z S T hS hT
  rintro ⟨f, hb, hf⟩
  have h := hf b
  rw [hS, map_mul, hb, hT] at h
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ZMod 2, g = fun i => if i.val = 2 then 1 else 0 := ⟨_, rfl⟩
  have ey : MvPolynomial.eval g y = 0 := by
    simp [y, hg]
  have ez : MvPolynomial.eval g z = 1 := by
    simp [z, hg]
  have h2 := congrArg (MvPolynomial.eval g) h
  rw [map_mul, map_add, map_mul, ey, ez, mul_zero, mul_zero, zero_add] at h2
  exact absurd h2 (by decide)

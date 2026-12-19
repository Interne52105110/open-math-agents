import OMAStatements.S_mo_389219
import Mathlib

/-!
F(z, w) = (z^2 - w/5 - 1, z) has the polynomial inverse (u, v) ↦ (v, 5 (v^2 - 1 - u)),
so F is bijective, hence every iterate is bijective and (0, 0) has exactly one preimage.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  have hF : Function.Bijective OMA.S_mo_389219.F := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q => (q.2, 5 * (q.2 ^ 2 - 1 - q.1)), ?_, ?_⟩
    · rintro ⟨z, w⟩
      show ((z, 5 * (z ^ 2 - 1 - (z ^ 2 - w / 5 - 1))) : ℂ × ℂ) = (z, w)
      rw [Prod.mk.injEq]
      exact ⟨rfl, by ring⟩
    · rintro ⟨u, v⟩
      show ((v ^ 2 - 5 * (v ^ 2 - 1 - u) / 5 - 1, v) : ℂ × ℂ) = (u, v)
      rw [Prod.mk.injEq]
      exact ⟨by ring, rfl⟩
  exact (hF.iterate n).existsUnique (0, 0)

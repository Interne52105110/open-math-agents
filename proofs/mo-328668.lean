import OMAStatements.S_mo_328668
import Mathlib

/-! The pointwise product of two functionals is not additive in general: on `(ZMod 2)²` the product
of the two coordinates vanishes at `(1, 0)` and at `(0, 1)` but is `1` at their sum. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328668.main) := by
  intro h
  obtain ⟨D, hD⟩ := h (ZMod 2 × ZMod 2)
  have h4 : D (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
      (((1 : ZMod 2), (0 : ZMod 2)) + ((0 : ZMod 2), (1 : ZMod 2)))
      = D (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
          ((1 : ZMod 2), (0 : ZMod 2))
        + D (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
          ((0 : ZMod 2), (1 : ZMod 2)) := map_add _ _ _
  rw [hD, hD, hD] at h4
  exact absurd h4 (by decide)

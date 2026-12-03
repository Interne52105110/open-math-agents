import OMAStatements.S_mo_398021
import Mathlib

/-!
If `p` has no zero on `S`, take `q = p`: then `p * q` is a nonzero square at every point of
`S`, hence positive. Conversely a positive product cannot have a vanishing factor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_398021.main := by
  intro n m g p S _
  constructor
  · intro h
    refine ⟨p, fun x hx => ?_⟩
    rw [map_mul]
    exact mul_self_pos.mpr (h x hx)
  · rintro ⟨q, hq⟩ x hx h0
    have h1 := hq x hx
    rw [map_mul, h0, zero_mul] at h1
    exact lt_irrefl _ h1

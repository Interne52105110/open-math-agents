import OMAStatements.S_mo_312339
import Mathlib

/-!
Expand the twisted Leibniz rule and cancel the mixed terms using anticommutation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hi hs hd hc hz hh
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [hh, hh, hh]
    noncomm_ring
  · intro b
    rw [map_sub, hd, hd, hz, hc]
    noncomm_ring
  intro t ht
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [map_sub, map_add, map_mul, hs, ht, hi]
    noncomm_ring
  · intro a b
    rw [hd, map_mul]
    noncomm_ring
  · simp [hc, hs, ht]
  · simp only [map_add, map_mul, hd, hh, hz, hc, hs, ht, map_neg]
    noncomm_ring
  · intro b
    simp only [map_sub, map_add, map_mul, hd, hh, hs, ht, hi]
    noncomm_ring

import OMAStatements.S_mo_473507
import Mathlib

/-!
Lift the image under the outgoing map, then correct the lift by an
element from the preceding group. For injectivity chase a kernel element
back through two consecutive maps.
-/

open OMA.S_mo_473507 in
theorem OMA.solution : type_of% @OMA.S_mo_473507.main := by
  intro M M' C C' P P' _ _ _ _ _ _ u v w u' v' w' m c p
    huv hvw hwu huv' hvw' hwu' hu hv hw n hm hmn hc hcn
  have ms : ∀ k, k ≤ n → Function.Surjective (m k) := by
    intro k hk
    rcases hk.eq_or_lt with rfl | h
    · exact hmn
    · exact (hm k h).2
  have ps : ∀ k, k ≤ n → Function.Surjective (p k) := by
    intro k hk y
    obtain ⟨x, hx⟩ := ms k hk (w' k y)
    have hux : u k x = 1 := by
      apply (hc k hk).1
      rw [hu, hx, map_one]
      exact (hwu' k _).2 ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (hwu k x).1 hux
    have hy : w' k (y / p k z) = 1 := by rw [map_div, ← hw, hx, div_self']
    obtain ⟨t, ht⟩ := (hvw' k _).1 hy
    have cs : Function.Surjective (c (k + 1)) := by
      rcases hk.eq_or_lt with rfl | h
      · exact hcn
      · exact (hc _ h).2
    obtain ⟨a, rfl⟩ := cs t
    exact ⟨v k a * z, by rw [map_mul, hv, ht, div_mul_cancel]⟩
  refine ⟨fun k hk => ⟨?_, ps k hk.le⟩, ps n le_rfl⟩
  apply (injective_iff_map_eq_one (p k)).2
  intro x hx
  have hwx : w k x = 1 := by
    apply (hm k hk).1
    rw [hw, hx, map_one, map_one]
  obtain ⟨z, rfl⟩ := (hvw k _).1 hwx
  rw [hv] at hx
  obtain ⟨a, ha⟩ := (huv' k _).1 hx
  obtain ⟨b, rfl⟩ := ms (k + 1) hk a
  apply (huv k _).2
  exact ⟨b, (hc _ hk).1 ((hu _ b).trans ha)⟩

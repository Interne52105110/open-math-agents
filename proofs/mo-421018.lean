import OMAStatements.S_mo_421018
import Mathlib

/-!
Pick `w ∈ H2` with `A2 w = vstar` and put `z = B w ∈ H1`, so `A z = vstar`. For every `u ∈ H2`,
`⟪v, A2 u⟫ = ⟪A z, A u⟫ = ⟪A z, B u⟫ = ⟪z, A (B u)⟫ = ⟪z, A2 u⟫` by the symmetry of `A`. Hence
`v - z` is orthogonal to the range of `A2`, which is everything, so `v = z ∈ H1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsurj v hv
  obtain ⟨vstar, hvs⟩ := hv
  obtain ⟨w, hw⟩ := hsurj vstar
  have hz : A (B w) = vstar := by rw [← hA2 w, hw]
  obtain ⟨u, hu⟩ := hsurj (v - (B w : E))
  have h1 : inner 𝕜 v (A2 u) = inner 𝕜 ((B w : H1) : E) (A2 u) := by
    rw [hvs u, ← hz, ← hB u, hsym (B w) (B u), ← hA2 u]
  have h2 : inner 𝕜 (v - (B w : E)) (A2 u) = 0 := by
    rw [inner_sub_left, h1, sub_self]
  rw [hu, inner_self_eq_zero] at h2
  have h3 : v = (B w : E) := sub_eq_zero.mp h2
  rw [h3]
  exact (B w).property

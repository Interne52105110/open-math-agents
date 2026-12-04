import OMAStatements.S_mo_467445
import Mathlib

/-!
The first two parts are unfoldings of the definitions. For the third, take a nonempty `A` in the
pointclass with a point `x0`. The cylinder over `A` is uniformized by some `S` in the binary
pointclass; the section of `S` at `x0` is a singleton `{b}` that belongs to the pointclass, and
`b` lies in `A`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467445.main := by
  intro X Γ
  refine ⟨⟨fun h A hA hne => ?_, fun h A hA hne => ?_⟩, fun D hD x hx => ?_,
    fun Δ h1 h2 h3 A hA hne => ?_⟩
  · obtain ⟨x, hx, hs⟩ := h A hA hne
    exact ⟨x, hx, hs⟩
  · obtain ⟨x, hx, hs⟩ := h A hA hne
    exact ⟨x, hx, hs⟩
  · obtain ⟨y, hy, hyD⟩ := hD {x} hx (Set.singleton_nonempty x)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hyD
  · obtain ⟨x0, hx0⟩ := hne
    obtain ⟨S, hSΔ, hSR, hS⟩ := h3 _ (h1 A hA)
    obtain ⟨b, hb, hbu⟩ := hS x0 ⟨x0, hx0⟩
    have hsec : (fun y : X => (x0, y)) ⁻¹' S = {b} := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hy => hbu y hy, fun hy => hy ▸ hb⟩
    have hΓ : ({b} : Set X) ∈ Γ := by
      rw [← hsec]
      exact h2 S hSΔ x0
    exact ⟨b, hSR hb, hΓ⟩

import OMAStatements.S_mo_183054
import Mathlib

/-!
Over the field ℚ, surjective linear maps have linear right inverses and injective ones have linear
left inverses. (a) With a section s of i, the lift is u ∘ s, unique since i is onto; p injective
gives d ∘ i = u. (b) With a retraction r of i and a section s of p, the lift is
u ∘ r + s ∘ (v - p ∘ u ∘ r). (c) For i : ⊥ → ℚ and p = 0, both 0 and id are lifts of the zero
square, so uniqueness fails.
-/

theorem OMA.solution : type_of% @OMA.S_mo_183054.main := by
  refine ⟨fun A B C D _ _ _ _ _ _ _ _ i p => ⟨fun hi hp => ?_, fun hi hp => ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := i.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hi)
    have hs' : ∀ b, i (s b) = b := fun b => LinearMap.congr_fun hs b
    intro u v huv
    have hsq : ∀ a, p (u a) = v (i a) := fun a => LinearMap.congr_fun huv a
    have h2 : ∀ b, p (u (s b)) = v b := fun b => by rw [hsq, hs']
    refine ⟨u.comp s, LinearMap.ext fun a => ?_, LinearMap.ext fun b => h2 b, fun _ e he _ =>
      LinearMap.ext fun b => ?_⟩
    · apply hp
      show p (u (s (i a))) = p (u a)
      rw [h2, hsq]
    · show e b = u (s b)
      rw [← he, LinearMap.comp_apply, hs']
  · obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
    have hr' : ∀ a, r (i a) = a := fun a => LinearMap.congr_fun hr a
    have hs' : ∀ x, p (s x) = x := fun x => LinearMap.congr_fun hs x
    intro u v huv
    have hsq : ∀ a, p (u a) = v (i a) := fun a => LinearMap.congr_fun huv a
    refine ⟨u.comp r + s.comp (v - p.comp (u.comp r)), LinearMap.ext fun a => ?_,
      LinearMap.ext fun b => ?_, fun h => absurd h (by decide)⟩
    · show u (r (i a)) + s (v (i a) - p (u (r (i a)))) = u a
      rw [hr', hsq, sub_self, map_zero, add_zero]
    · show p (u (r b) + s (v b - p (u (r b)))) = v b
      rw [map_add, hs']
      abel
  · intro h
    obtain ⟨d, -, -, h3⟩ := h 0 0 (by rw [LinearMap.zero_comp, LinearMap.zero_comp])
    have h0 := h3 rfl 0 (LinearMap.zero_comp _) (LinearMap.comp_zero _)
    have h1 := h3 rfl LinearMap.id
      (LinearMap.ext fun x => (Submodule.mem_bot ℚ).mp x.2) (LinearMap.zero_comp _)
    have := LinearMap.congr_fun (h1.trans h0.symm) 1
    rw [LinearMap.id_apply, LinearMap.zero_apply] at this
    exact one_ne_zero this

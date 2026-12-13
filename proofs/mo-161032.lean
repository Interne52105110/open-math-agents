import OMAStatements.S_mo_161032
import Mathlib

/-!
Exchange universal quantifiers directly. Test seriality with truth and
the other frame conditions with the appropriate successor or predecessor set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161032.main := by
  intro T D R
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro α t
    exact ⟨⟨fun h s r x => h x s r, fun h x s r => h s r x⟩,
      ⟨fun h s r x => h x s r, fun h x s r => h s r x⟩⟩
  · intro h t
    obtain ⟨s, r, _⟩ := h (fun _ => True) t (fun _ _ => trivial)
    exact ⟨s, r⟩
  · intro h φ t g
    obtain ⟨s, r⟩ := h t
    exact ⟨s, r, g s r⟩
  · intro h t
    obtain ⟨s, r, _⟩ := h (fun _ => True) t (fun _ _ => trivial)
    exact ⟨s, r⟩
  · intro h φ t g
    obtain ⟨s, r⟩ := h t
    exact ⟨s, r, g s r⟩
  · exact fun h a b c r s => h (R a) a (fun _ x => x) b r c s
  · exact fun h φ a g b r c s => g c (h a b c r s)
  · exact fun h a b c r s => h (fun x => R x c) c (fun _ x => x) b s a r
  · exact fun h φ c g b s a r => g a (h a b c r s)
  · intro h t a b r s
    obtain ⟨x, p, q⟩ := h (R a) t ⟨a, r, fun _ y => y⟩ b s
    exact ⟨x, q, p⟩
  · rintro h φ t ⟨a, r, g⟩ b s
    obtain ⟨x, p, q⟩ := h t a b r s
    exact ⟨x, q, g x p⟩
  · intro h t a b r s
    obtain ⟨x, p, q⟩ := h (fun x => R x a) t ⟨a, r, fun _ y => y⟩ b s
    exact ⟨x, q, p⟩
  · rintro h φ t ⟨a, r, g⟩ b s
    obtain ⟨x, p, q⟩ := h t a b r s
    exact ⟨x, q, g x p⟩

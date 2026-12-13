import OMAStatements.S_mo_238110
import Mathlib

/-!
Exactness around the bijective connecting map forces its adjacent
maps to vanish. The positive dimension excludes a section.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238110.main := by
  intro g hg A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ a b d e f ha hd h₁ h₂ h₃ h₄ hf h
  have hb (x : B) : b x = 0 := by
    apply h.1
    rw [map_zero]
    apply LinearMap.mem_ker.mp
    rw [h₂]
    exact ⟨x, rfl⟩
  have hz (x : B) : x = 0 := by
    have hx : x ∈ LinearMap.ker b := LinearMap.mem_ker.mpr (hb x)
    rw [h₁] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [Subsingleton.elim y 0, map_zero]
  have hs : Subsingleton B := ⟨fun x y => (hz x).trans (hz y).symm⟩
  have dn : d ≠ 0 := by
    intro he
    have hzero (x : D) : x = 0 := by
      obtain ⟨y, rfl⟩ := h.2 x
      rw [he, LinearMap.zero_apply]
    have : Subsingleton D := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hd
    omega
  have he : e = 0 := by
    apply LinearMap.ext
    intro x
    change e x = 0
    apply LinearMap.mem_ker.mp
    rw [h₃]
    exact h.2 x
  refine ⟨hs, Module.finrank_zero_of_subsingleton, dn, ?_, he, ?_, hf⟩
  · rintro ⟨s, hs'⟩
    apply dn
    apply LinearMap.ext
    intro x
    have hx : b (s x) = x := DFunLike.congr_fun hs' x
    rw [← hx, hb, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.ker_eq_bot, h₄, he, LinearMap.range_zero]

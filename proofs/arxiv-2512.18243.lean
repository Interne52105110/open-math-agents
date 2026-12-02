import OMAStatements.S_arxiv_2512_18243
import Mathlib

/-!
Since `u` is singular it lies in the cone and is neither `0` nor a ray generator, so `height u > 1`.
From `w = u + a` and `height w ≤ 2` we get `height a < 1`, so `a` is in the cone with height at
most `1`, hence `a = 0` or `a` is a ray generator; the latter has height `1`, impossible. So
`a = 0` and `w = u`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18243.main := by
  rintro d _ C R S height hray hterminal hsingular w _ hw2 u hu ⟨a, ha, hwa⟩
  have hu' := hsingular hu
  have huC : u ∈ C := hu'.1
  have hu1 : 1 < height u := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : u ∈ {v | v ∈ C ∧ height v ≤ 1} := ⟨huC, hle⟩
    rw [hterminal] at h1
    exact hu'.2 h1
  have hh : height w = height u + height a := by rw [hwa, map_add]
  have ha1 : height a ≤ 1 := by linarith
  have haT : a ∈ {v | v ∈ C ∧ height v ≤ 1} := ⟨ha, ha1⟩
  rw [hterminal] at haT
  rcases haT with h0 | hR
  · rw [hwa, Set.mem_singleton_iff.mp h0, add_zero]
  · exfalso
    have h2 := hray a hR
    linarith

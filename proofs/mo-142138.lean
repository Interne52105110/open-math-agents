import OMAStatements.S_mo_142138
import Mathlib

/-!
Write `g (1, 0) = (a, c)` and `g (0, 1) = (b, d)`. Preservation of `q` gives `a² - c² = 1` and
`d² - b² = 1`; factoring, `(a - c)(a + c) = 1` over `ℤ` forces `c = 0`, `a = ±1`, and likewise
`b = 0`, `d = ±1`. Applying preservation to `(1, 0) + v`, `(0, 1) + v` and `v` (additivity of `g`)
gives `a (g v)₁ = v₁` and `d (g v)₂ = v₂`, hence `g v = (a v₁, d v₂)`. The converse is a direct
computation. For the second part, such a `g` is an involution, so mapping `V` into itself is the
same as preserving membership in both directions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_142138.main := by
  have sq1 : ∀ s : ℤ, s = 1 ∨ s = -1 → s * s = 1 := by
    rintro s (rfl | rfl) <;> norm_num
  have key : ∀ x y : ℤ, x ^ 2 - y ^ 2 = 1 → y = 0 ∧ (x = 1 ∨ x = -1) := by
    intro x y hxy
    have h1 : (x - y) * (x + y) = 1 := by linear_combination hxy
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  have part1 : ∀ g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ), OMA.S_mo_142138.PreservesQ g ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∀ v, g v = (s * v.1, t * v.2) := by
    intro g
    constructor
    · intro h
      have h10 : (g (1, 0)).1 ^ 2 - (g (1, 0)).2 ^ 2 = (1 : ℤ) ^ 2 - 0 ^ 2 := h (1, 0)
      have h01 : (g (0, 1)).1 ^ 2 - (g (0, 1)).2 ^ 2 = (0 : ℤ) ^ 2 - 1 ^ 2 := h (0, 1)
      obtain ⟨hc, ha⟩ := key (g (1, 0)).1 (g (1, 0)).2 (by linear_combination h10)
      obtain ⟨hb, hd⟩ := key (g (0, 1)).2 (g (0, 1)).1 (by linear_combination (-1 : ℤ) * h01)
      refine ⟨(g (1, 0)).1, (g (0, 1)).2, ha, hd, ?_⟩
      intro v
      have pv : (g v).1 ^ 2 - (g v).2 ^ 2 = v.1 ^ 2 - v.2 ^ 2 := h v
      have p1 : ((g (1, 0)).1 + (g v).1) ^ 2 - ((g (1, 0)).2 + (g v).2) ^ 2
          = (1 + v.1) ^ 2 - (0 + v.2) ^ 2 := by
        have h1 := h ((1, 0) + v)
        rw [map_add] at h1
        exact h1
      have p2 : ((g (0, 1)).1 + (g v).1) ^ 2 - ((g (0, 1)).2 + (g v).2) ^ 2
          = (0 + v.1) ^ 2 - (1 + v.2) ^ 2 := by
        have h1 := h ((0, 1) + v)
        rw [map_add] at h1
        exact h1
      rw [hc] at p1
      rw [hb] at p2
      ext
      · show (g v).1 = (g (1, 0)).1 * v.1
        rcases ha with ha | ha
        · rw [ha] at p1 ⊢
          linarith
        · rw [ha] at p1 ⊢
          linarith
      · show (g v).2 = (g (0, 1)).2 * v.2
        rcases hd with hd | hd
        · rw [hd] at p2 ⊢
          linarith
        · rw [hd] at p2 ⊢
          linarith
    · rintro ⟨s, t, hs, ht, hg⟩
      intro v
      rw [hg v]
      show (s * v.1) ^ 2 - (t * v.2) ^ 2 = v.1 ^ 2 - v.2 ^ 2
      linear_combination (v.1 ^ 2) * sq1 s hs - (v.2 ^ 2) * sq1 t ht
  refine ⟨part1, ?_⟩
  intro V g
  constructor
  · rintro ⟨hq, hV⟩
    obtain ⟨s, t, hs, ht, hg⟩ := (part1 g).1 hq
    refine ⟨s, t, hs, ht, hg, ?_⟩
    intro v hv
    rw [← hg v]
    exact (hV v).1 hv
  · rintro ⟨s, t, hs, ht, hg, hV⟩
    refine ⟨(part1 g).2 ⟨s, t, hs, ht, hg⟩, ?_⟩
    intro v
    constructor
    · intro hv
      rw [hg v]
      exact hV v hv
    · intro hv
      have h1 : (s * (g v).1, t * (g v).2) ∈ V := hV (g v) hv
      have h2 : (s * (g v).1, t * (g v).2) = v := by
        rw [hg v]
        ext
        · show s * (s * v.1) = v.1
          rw [← mul_assoc, sq1 s hs, one_mul]
        · show t * (t * v.2) = v.2
          rw [← mul_assoc, sq1 t ht, one_mul]
      rw [h2] at h1
      exact h1

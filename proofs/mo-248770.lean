import OMAStatements.S_mo_248770
import Mathlib

/-!
Convexity of the ray: a convex combination keeps the lower bound on the first coordinate
and the linear relation y = 4x. The eigenvalue part is positivity plus ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨?_, ?_⟩
  · intro c x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hx2, hy2]
      ring
  · intro l hl
    refine ⟨by positivity, by ring⟩

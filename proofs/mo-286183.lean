import OMAStatements.S_mo_286183
import Mathlib

/-!
Take `u = v = -(x ^ 2 + y ^ 2)`, a smooth strictly concave function with its unique maximum at
the origin, and `T = {0}`. The origin is not better or worse than itself, and every other point
is strictly worse than the origin for both functions, so it fails the defining condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  have hc : ContDiff ℝ 1 (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg
  have hsq : ∀ s t : ℝ, ¬ (0 < s ^ 2 + t ^ 2) → s = 0 ∧ t = 0 := by
    intro s t h
    have h1 : s ^ 2 = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have h2 : t ^ 2 = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    exact ⟨(pow_eq_zero_iff two_ne_zero).mp h1, (pow_eq_zero_iff two_ne_zero).mp h2⟩
  have hs : StrictConcaveOn ℝ Set.univ (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) := by
    refine ⟨convex_univ, ?_⟩
    rintro ⟨x1, x2⟩ - ⟨y1, y2⟩ - hxy a b ha hb hab
    have hD : 0 < (x1 - y1) ^ 2 + (x2 - y2) ^ 2 := by
      by_contra hneg
      obtain ⟨e1, e2⟩ := hsq _ _ hneg
      apply hxy
      rw [sub_eq_zero.mp e1, sub_eq_zero.mp e2]
    show a * (-(x1 ^ 2 + x2 ^ 2)) + b * (-(y1 ^ 2 + y2 ^ 2))
      < -((a * x1 + b * y1) ^ 2 + (a * x2 + b * y2) ^ 2)
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_pos (mul_pos ha hb) hD]
  refine ⟨fun x => -(x.1 ^ 2 + x.2 ^ 2), fun x => -(x.1 ^ 2 + x.2 ^ 2), {0}, 0,
    hc, hs, hc, hs, ?_, rfl⟩
  intro x
  constructor
  · intro hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx
    subst hy
    exact ⟨fun h => lt_irrefl _ (And.left h), fun h => lt_irrefl _ (And.left h)⟩
  · intro h
    rw [Set.mem_singleton_iff]
    by_contra hx
    have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
      by_contra hneg
      obtain ⟨e1, e2⟩ := hsq _ _ hneg
      exact hx (Prod.ext e1 e2)
    have hlt : -(x.1 ^ 2 + x.2 ^ 2) < -((0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) := by
      simp only [Prod.fst_zero, Prod.snd_zero]
      nlinarith
    exact (h 0 (Set.mem_singleton 0)).1 (And.intro hlt hlt)

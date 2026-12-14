import OMAStatements.S_mo_344874
import Mathlib

/-!
For an equilateral triangle at least two of the three lengths coincide.
The projection therefore lies on one of three perpendicular bisectors.
Their product gives a nonzero polynomial of degree at most three.
-/

open OMA.S_mo_344874 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344874.main) := by
  intro h
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : triangle (-1, 0) (1, 0) (0, r) := by
    norm_num [triangle]
    positivity
  obtain ⟨p, _, hp, hv⟩ := h _ _ _ ht
  let b : MvPolynomial (Fin 2) ℝ := C r * X 1 - C 1
  let q : MvPolynomial (Fin 2) ℝ := X 0 * (X 0 + b) * (X 0 - b)
  have hn : q ≠ 0 := by
    intro he
    have hh := congrArg (eval ![(2 : ℝ), 0]) he
    norm_num [q, b] at hh
  have hdeg : q.totalDegree ≤ 3 := by
    have hb : b.totalDegree ≤ 1 := by
      refine (totalDegree_sub_C_le _ _).trans ((totalDegree_mul _ _).trans ?_)
      simp
    have hx : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := (totalDegree_X _).le
    have hu := (totalDegree_add (X 0) b).trans (max_le hx hb)
    have hw := (totalDegree_sub (X 0) b).trans (max_le hx hb)
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add hx hu)) hw)
  suffices hvq : vanishesOnProjections (-1, 0) (1, 0) (0, r) q by
    have := totalDegree_le_of_dvd_of_isDomain ((hv q).mp hvq) hn
    omega
  rintro ⟨x, y⟩ ⟨z, u, v, w, k, hu, hv', hw, _, _, ha, hb, hc, hab, hbc, hca⟩
  norm_num [sqDist, hr] at ha hb hc hab hbc hca
  norm_num [q, b]
  by_cases huv : u = v
  · subst v
    have hx : x = 0 := by linarith
    simp [hx]
  by_cases huw : u = w
  · subst w
    have hx : x + (r * y - 1) = 0 := by linarith
    simp [hx]
  by_cases hvw : v = w
  · subst w
    have hx : x - (r * y - 1) = 0 := by linarith
    simp [hx]
  have h₁ : u + v - 2 * k * w = 0 := by
    apply (mul_eq_zero.mp (show (u - v) * (u + v - 2 * k * w) = 0 by linarith)).resolve_left
    exact sub_ne_zero.mpr huv
  have h₂ : u + w - 2 * k * v = 0 := by
    apply (mul_eq_zero.mp (show (u - w) * (u + w - 2 * k * v) = 0 by linarith)).resolve_left
    exact sub_ne_zero.mpr huw
  have hk := (mul_eq_zero.mp (show (v - w) * (1 + 2 * k) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hvw)
  linarith [congrArg (fun t : ℝ => t * w) hk]

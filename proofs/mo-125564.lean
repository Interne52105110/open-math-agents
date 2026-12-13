import OMAStatements.S_mo_125564
import Mathlib

/-!
Pair the sine factors into signed minors of the doubled cosine matrix.
For size three, clearing denominators leaves a multiple of its determinant,
which vanishes by the cosine difference formula.
-/

open OMA.S_mo_125564 in
theorem OMA.solution : type_of% @OMA.S_mo_125564.main := by
  have minor (x y u v : ℝ) :
      2 * Real.sin (y - x) * (2 * Real.sin (u - v)) =
      (2 * Real.cos (x - v)) * (2 * Real.cos (y - u)) -
      (2 * Real.cos (x - u)) * (2 * Real.cos (y - v)) := by
    simp only [Real.cos_sub, Real.sin_sub]
    ring
  constructor
  · intro μ ν hn
    have pairs : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) =
        {(0, 1)} := by decide
    simp only [Matrix.det_fin_two, Matrix.of_apply, pairs, Finset.prod_singleton,
      Fintype.prod_prod_type, Fin.prod_univ_two]
    rw [minor]
    field_simp [hn]
  · intro μ ν hn
    have pairs : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) =
        {(0, 1), (0, 2), (1, 2)} := by decide
    have regroup (a b c d e f : ℝ) : a * (b * c) * (d * (e * f)) =
        a * d * (b * e) * (c * f) := by ring
    have alg (a b c d e f g h i : ℝ)
        (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
        (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
        (hg : g ≠ 0) (hh : h ≠ 0) (hi : i ≠ 0)
        (hz : a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g = 0) :
        1/a * (1/e) * (1/i) - 1/a * (1/f) * (1/h) - 1/b * (1/d) * (1/i) +
        1/b * (1/f) * (1/g) + 1/c * (1/d) * (1/h) - 1/c * (1/e) * (1/g) =
        (b*d-a*e) * (c*g-a*i) * (f*h-e*i) /
          (a*b*c * (d*e*f) * (g*h*i)) := by
      field_simp
      linear_combination a * e * i * hz
    simp only [Matrix.det_fin_three, Matrix.of_apply, pairs,
      Fintype.prod_prod_type, Fin.prod_univ_three]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      regroup, minor, minor, minor]
    have nz (i j) := mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (hn i j)
    apply alg _ _ _ _ _ _ _ _ _ (nz 0 0) (nz 0 1) (nz 0 2) (nz 1 0) (nz 1 1)
      (nz 1 2) (nz 2 0) (nz 2 1) (nz 2 2)
    simp only [Real.cos_sub]
    ring

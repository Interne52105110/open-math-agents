import OMAStatements.S_mo_88799
import Mathlib

/-!
Every affine function h satisfies h x = sum_i coord_i(x) h(b i) (barycentric coordinates).
So f x * g x expands pointwise as a double sum of constants times coord_i x * coord_j x.
These are continuous, hence integrable on the compact set P; linearity of the integral concludes.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_88799.main := by
  intro P hP b f g
  have key : ∀ (h : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x : ℝ × ℝ), h x = ∑ i, b.coord i x * h (b i) := by
    intro h x
    conv_lhs => rw [← b.affineCombination_coord_eq_self x]
    rw [Finset.map_affineCombination (hw := b.sum_coord_apply_eq_one x),
      Finset.affineCombination_eq_linear_combination (hw := b.sum_coord_apply_eq_one x)]
    simp only [Function.comp_apply, smul_eq_mul]
  have hpt : (fun x => f x * g x) = fun x =>
      ∑ i, ∑ j, (f (b i) * g (b j)) * (b.coord i x * b.coord j x) := by
    funext x
    rw [key f x, key g x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j, Integrable
      (fun x => (f (b i) * g (b j)) * (b.coord i x * b.coord j x)) (volume.restrict P) := by
    intro i j
    have hc : Continuous fun x : ℝ × ℝ => (f (b i) * g (b j)) * (b.coord i x * b.coord j x) :=
      continuous_const.mul (((b.coord i).continuous_of_finiteDimensional).mul
        ((b.coord j).continuous_of_finiteDimensional))
    exact hc.continuousOn.integrableOn_compact hP
  rw [hpt, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

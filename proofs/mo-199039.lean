import OMAStatements.S_mo_199039
import Mathlib

/-!
Each exponential has norm one. Move the finite sums inside the integral
and factor the integrand into a complex sum times its conjugate.
-/

open OMA.S_mo_199039 MeasureTheory ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro E _ _ _ P _ hm
  let e := fun (x : E) (u : E →ₗ[ℝ] ℝ) => Complex.exp (Complex.I * (u x : ℂ))
  have hn (x : E) (u : E →ₗ[ℝ] ℝ) : ‖e x u‖ = 1 := by
    simp [e, Complex.norm_exp]
  have hi (x : E) : Integrable (e x) P := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact (show Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) by
        fun_prop).comp_aestronglyMeasurable (hm x)
    · exact Filter.Eventually.of_forall fun u => (hn x u).le
  have hc (x : E) (u : E →ₗ[ℝ] ℝ) : conj (e x u) = e (-x) u := by
    simp [e, ← Complex.exp_conj]
  refine ⟨by simp [charFunc], ?_, ?_, ?_⟩
  · intro x
    change ‖∫ u, e x u ∂P‖ ≤ 1
    apply (norm_integral_le_integral_norm _).trans
    simp [hn]
  · intro x
    change (∫ u, e (-x) u ∂P) = conj (∫ u, e x u ∂P)
    rw [← integral_conj]
    simp_rw [hc]
  · intro n c f
    let F := fun (j k : Fin n) (u : E →ₗ[ℝ] ℝ) =>
      c j * star (c k) * e (f j - f k) u
    have hF (j k) : Integrable (F j k) P := (hi _).const_mul _
    have eq (j k) : c j * star (c k) * charFunc P (f j - f k) =
        ∫ u, F j k u ∂P := (integral_const_mul _ _).symm
    have hj (j) : Integrable (fun u => ∑ k, F j k u) P :=
      integrable_finsetSum _ fun k _ => hF j k
    simp_rw [eq, ← integral_finsetSum _ (fun k _ => hF _ k)]
    rw [← integral_finsetSum _ (fun j _ => hj j)]
    change 0 ≤ RCLike.re (∫ u, ∑ j, ∑ k, F j k u ∂P)
    rw [← integral_re (integrable_finsetSum Finset.univ (fun j _ => hj j))]
    apply integral_nonneg
    intro u
    let z := fun j => c j * e (f j) u
    have hz (j k) : F j k u = z j * conj (z k) := by
      simp only [F,z,map_mul,hc,Complex.star_def]
      unfold e
      rw [map_sub, map_neg, Complex.ofReal_sub, Complex.ofReal_neg, sub_eq_add_neg,
        mul_add, Complex.exp_add]
      ring
    change 0 ≤ (∑ j, ∑ k, F j k u).re
    simp_rw [hz, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← map_sum]
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

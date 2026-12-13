import OMAStatements.S_mo_393881
import Mathlib

/-!
Take the m-th power of the sum of squares. Evaluation detects nonzero polynomials over the infinite field of rationals.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_393881.main := by
  intro n l D _ f hf hne m hm
  let g := ∑ i, f i ^ 2
  have vanish (a : Fin (n+1) → ℚ) : eval a g = 0 ↔ ∀ i, eval a (f i) = 0 := by
    simp only [g, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (eval a (f i)))]
    simp
  have hg : g ≠ 0 := by
    intro e
    obtain ⟨i, hi⟩ := hne
    apply hi
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    exact (vanish a).mp (by rw [e, map_zero]) i
  refine ⟨g ^ m, pow_ne_zero m hg, ?_, ?_⟩
  · have hh : g.IsHomogeneous (D * 2) :=
      IsHomogeneous.sum _ _ _ (fun i _ => (hf i).pow 2)
    rw [show 2 * m * D = D * 2 * m by ring]
    exact hh.pow m
  intro a
  exact and_congr_right fun _ => by
    rw [map_pow, pow_eq_zero_iff hm.ne']
    exact vanish a

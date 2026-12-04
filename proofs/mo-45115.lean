import OMAStatements.S_mo_45115
import Mathlib

/-!
The first part is monotonicity of measures. For the second part take the polynomial
`X (i, 0) ^ 2 + X (i, 1) ^ 2 - 1` for one index `i`: it is nonzero, has total degree at most `2`,
and vanishes on the torus, so every thickening of its zero set contains the torus.
-/

theorem OMA.solution : type_of% @OMA.S_mo_45115.main := by
  intro k hk d hd
  constructor
  · intro q _ ε _ μ
    exact MeasureTheory.measure_mono Set.inter_subset_right
  · obtain ⟨i0⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine ⟨MvPolynomial.X (i0, 0) ^ 2 + MvPolynomial.X (i0, 1) ^ 2 - 1, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrArg (MvPolynomial.eval (fun _ => (0 : ℝ))) h
      simp at h0
    · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      rw [MvPolynomial.totalDegree_one]
      refine max_le ((MvPolynomial.totalDegree_add _ _).trans ?_) (Nat.zero_le _)
      rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow, max_self]
      exact hd
    · intro ε hε
      have hsub : OMA.S_mo_45115.torus k ⊆ Metric.thickening ε
          {x : OMA.S_mo_45115.Ambient k | MvPolynomial.eval (fun j => x j)
            (MvPolynomial.X (i0, 0) ^ 2 + MvPolynomial.X (i0, 1) ^ 2 - 1) = 0} := by
        intro x hx
        refine Metric.self_subset_thickening hε _ ?_
        show MvPolynomial.eval (fun j => x j)
            (MvPolynomial.X (i0, 0) ^ 2 + MvPolynomial.X (i0, 1) ^ 2 - 1) = 0
        simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, map_one]
        linarith [hx i0]
      have heq := Set.inter_eq_right.mpr hsub
      exact ⟨heq, fun μ => by rw [heq]⟩

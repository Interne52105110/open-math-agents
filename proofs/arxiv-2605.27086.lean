import OMAStatements.S_arxiv_2605_27086
import Mathlib

/-!
Diagonalise the positive definite matrix A: its eigenvalues are positive, their product is the
determinant r ^ 2 and their sum is the trace. The weighted AM-GM inequality with weights 1/d gives
the bound, and its equality case says all eigenvalues equal r ^ (2/d); the spectral theorem then
gives A = r ^ (2/d) • 1. The converse is a direct trace computation.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_27086.main := by
  intro d hd r hr A hA hdet
  have hH : A.IsHermitian := hA.isHermitian
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i => hA.eigenvalues_pos i
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have htr : A.trace = ∑ i, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
  have hprod : ∏ i, hH.eigenvalues i = r ^ 2 := by
    rw [← hdet]
    simpa using hH.det_eq_prod_eigenvalues.symm
  have hw : ∑ _i : Fin d, 1 / (d : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hd'.ne'
  have hgeom : ∏ i, hH.eigenvalues i ^ (1 / (d : ℝ)) = r ^ (2 / (d : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => (hpos i).le), hprod, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have harith : ∑ i, 1 / (d : ℝ) * hH.eigenvalues i = 1 / (d : ℝ) * A.trace := by
    rw [htr, Finset.mul_sum]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (d : ℝ))
    hH.eigenvalues (fun _ _ => by positivity) hw (fun i _ => (hpos i).le)
  rw [hgeom, harith] at hamgm
  refine ⟨?_, ⟨fun heq => ?_, fun h => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left hamgm hd'.le
    rwa [← mul_assoc, mul_one_div_cancel hd'.ne', one_mul] at this
  · have hiff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
      (fun _ => 1 / (d : ℝ)) hH.eigenvalues (fun _ _ => by positivity) hw (fun i _ => (hpos i).le)
    have hmean : ∑ i, 1 / (d : ℝ) * hH.eigenvalues i = r ^ (2 / (d : ℝ)) := by
      rw [harith, heq, ← mul_assoc, one_div_mul_cancel hd'.ne', one_mul]
    have hall := hiff.mp (by rw [hgeom, hmean])
    have hfun : (RCLike.ofReal ∘ hH.eigenvalues : Fin d → ℝ) = fun _ => r ^ (2 / (d : ℝ)) := by
      funext i
      rw [← hmean]
      exact hall i (Finset.mem_univ i)
    rw [hH.spectral_theorem, hfun, ← Matrix.smul_one_eq_diagonal, map_smul, map_one]
  · rw [h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

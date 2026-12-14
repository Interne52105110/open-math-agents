import OMAStatements.S_mo_136963
import Mathlib

/-!
Subtract the spatial functional from the forcing. Evaluate the difference
on separated tests, using their almost everywhere values and commuting
the inner product with the integral of the compactly supported test term.
-/

open OMA.S_mo_136963 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  rintro V H _ _ _ _ _ _ T _ i _ _ A u f u₀ ⟨hs, hi⟩
  refine ⟨⟨f - A.onTime u, ?_, sub_add_cancel _ _⟩, hi⟩
  intro φ
  apply ContinuousLinearMap.ext
  intro v
  have ht : Integrable (fun t => deriv φ.toFun t • i (u t)) (timeMeasure T) :=
    (((Lp.memLp u).continuousLinearMap_comp i).locallyIntegrable (by norm_num)
      ).integrable_smul_left_of_hasCompactSupport
        (φ.smooth.continuous_deriv (by simp)) φ.compact.deriv
  have he : (fun t => separatedTest φ v t) =ᵐ[timeMeasure T] fun t => φ.toFun t • v := by
    have hm : MemLp φ.toFun 2 (timeMeasure T) :=
      φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
    let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip v
    refine (L.coeFn_compLp' (hm.toLp φ.toFun)).trans ?_
    filter_upwards [hm.coeFn_toLp] with t h
    exact congrArg L h
  have ha : A.onTime u (separatedTest φ v) =
      ∫ t, φ.toFun t * A.atTime t (u t) v ∂timeMeasure T := by
    rw [A.pairing]
    apply integral_congr_ae
    filter_upwards [he] with t h
    rw [h, map_smul, smul_eq_mul]
  change -inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂timeMeasure T) (i v) =
    f (separatedTest φ v) - A.onTime u (separatedTest φ v)
  rw [ha, ← hs v φ, add_sub_cancel_right, real_inner_comm, ← integral_inner ht]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [real_inner_smul_right, real_inner_comm]

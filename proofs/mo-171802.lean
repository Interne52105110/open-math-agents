import OMAStatements.S_mo_171802
import Mathlib

/-!
Take a dense sequence `z` of the separable space `E`. For every `n` the hypothesis gives an operator
`R n` of finite rank and norm at most `C` moving each of `z 0, ..., z n` by less than `1 / (n + 1)`.
By an `ε / 3` argument and the uniform bound `C`, `R n y → y` for every `y`, so
`S n := B ∘ R n ∘ A` has finite rank, norm at most `‖B‖ * C * ‖A‖`, and `S n x → B (A x) = T x`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_171802.main := by
  intro X Y E _ _ _ _ _ _ _ _ _ _ A B T C hT hyp
  classical
  subst hT
  choose R hfin hnorm hclose using fun n : ℕ =>
    hyp ((Finset.range (n + 1)).image (TopologicalSpace.denseSeq E)) (1 / ((n : ℝ) + 1))
      (by positivity)
  have hRC : ∀ n, ‖R n‖ ≤ (C : ℝ) := fun n => by
    have := hnorm n
    rw [← NNReal.coe_le_coe, coe_nnnorm] at this
    exact this
  refine ⟨fun n => B.comp ((R n).comp A), fun n => ⟨?_, ?_⟩, ?_⟩
  · have := hfin n
    have h1 : (B.comp ((R n).comp A)).toLinearMap.range ≤
        Submodule.map B.toLinearMap (R n).toLinearMap.range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨R n (A x), ⟨A x, rfl⟩, rfl⟩
    exact Submodule.finiteDimensional_of_le h1
  · calc ‖B.comp ((R n).comp A)‖ ≤ ‖B‖ * ‖(R n).comp A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B‖ * (‖R n‖ * ‖A‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖B‖ * (C * ‖A‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRC n) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖B‖ * C * ‖A‖ := by ring
  · have hR : ∀ y : E, Tendsto (fun n => R n y) atTop (𝓝 y) := by
      intro y
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt y
        (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 3)) hC)
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 3))
      refine ⟨max k M, fun n hn => ?_⟩
      have hkn : k ≤ n := le_trans (le_max_left _ _) hn
      have hMn : M ≤ n := le_trans (le_max_right _ _) hn
      have hz : TopologicalSpace.denseSeq E k ∈
          (Finset.range (n + 1)).image (TopologicalSpace.denseSeq E) :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), rfl⟩
      have h1 := hclose n _ hz
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMn 1)
      have h3 : dist (R n y) (R n (TopologicalSpace.denseSeq E k)) ≤
          C * dist y (TopologicalSpace.denseSeq E k) := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hRC n) (norm_nonneg _))
      have h5 : ((C : ℝ) + 1) * dist y (TopologicalSpace.denseSeq E k) < ε / 3 :=
        (lt_div_iff₀' hC).mp hk
      have h7 := dist_triangle4 (R n y) (R n (TopologicalSpace.denseSeq E k))
        (TopologicalSpace.denseSeq E k) y
      rw [dist_comm (TopologicalSpace.denseSeq E k) y] at h7
      linarith
    intro x
    exact (B.continuous.tendsto _).comp (hR (A x))

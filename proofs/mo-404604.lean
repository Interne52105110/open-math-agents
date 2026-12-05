import OMAStatements.S_mo_404604
import Mathlib

/-!
X and Y send a coefficient vector c to the combinations of the snapshots. A linear map A with
A (z i.castSucc) = z i.succ exists iff A ∘ X = Y is solvable, iff ker X ≤ ker Y (factor Y through
the range of X and extend from that subspace). For the second part, Y G = A X G = A P, and
A u - A P u = A (u - P u) where u - P u lies in ker P and has norm at most the norm of u.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z X Y
  have hX : ∀ c, X c = ∑ i, c i • z i.castSucc := fun c => by
    show (∑ i : Fin m, (LinearMap.proj i).smulRight (z i.castSucc)) c = _
    rw [LinearMap.sum_apply]
    rfl
  have hY : ∀ c, Y c = ∑ i, c i • z i.succ := fun c => by
    show (∑ i : Fin m, (LinearMap.proj i).smulRight (z i.succ)) c = _
    rw [LinearMap.sum_apply]
    rfl
  have hXe : ∀ i : Fin m, X (Pi.single i 1) = z i.castSucc := fun i => by
    simp [hX, Pi.single_apply]
  have hYe : ∀ i : Fin m, Y (Pi.single i 1) = z i.succ := fun i => by
    simp [hY, Pi.single_apply]
  have hAXY : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → A.comp X = Y := fun A hA =>
    LinearMap.ext fun c => by
      rw [LinearMap.comp_apply, hX, hY, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hA i]
  refine ⟨⟨fun ⟨A, hA⟩ => fun c hc => ?_, fun hker => ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker] at hc ⊢
    rw [← hAXY A hA, LinearMap.comp_apply, hc, map_zero]
  · let f₀ : LinearMap.range X →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((LinearMap.ker X).liftQ Y hker).comp X.quotKerEquivRange.symm.toLinearMap
    obtain ⟨A, hA⟩ := LinearMap.exists_extend f₀
    have key : ∀ c, A (X c) = Y c := fun c => by
      have h := LinearMap.congr_fun hA ⟨X c, LinearMap.mem_range_self X c⟩
      have h2 := X.quotKerEquivRange_symm_apply_image c (LinearMap.mem_range_self X c)
      change A (X c) = (LinearMap.ker X).liftQ Y hker
        (X.quotKerEquivRange.symm ⟨X c, LinearMap.mem_range_self X c⟩) at h
      rw [h2] at h
      exact h
    refine ⟨A, fun i => ?_⟩
    rw [← hXe i, key, hYe i]
  · intro A P G hA hXG hPP hcontr
    have hYG : Y.comp G = A.comp P := by
      rw [← hAXY A hA, LinearMap.comp_assoc, hXG]
    refine ⟨hYG, fun ε hε => ⟨fun h u hu => ?_, fun h u => ?_⟩⟩
    · have := h u
      rw [hYG, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero, sub_zero] at this
      exact this
    · rw [hYG, LinearMap.comp_apply, ← map_sub]
      have hw : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hPP, sub_self]
      exact (h _ hw).trans (mul_le_mul_of_nonneg_left (hcontr u) hε)

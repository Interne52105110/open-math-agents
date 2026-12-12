import OMAStatements.S_mo_369329
import Mathlib

/-!
Following Mathlib's Poisson summation file: the translates `f (· + n)` of a Schwartz function
have locally summable sup norms (decay `|x| ^ (-2)`), so `∑' n, f (· + n)` converges in `C(ℝ, ℂ)`.
Reindexing `n ↦ -n` identifies it with the periodization, which gives continuity and pointwise
absolute summability; periodicity is the reindexing `n ↦ n - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  intro φ
  let f : C(ℝ, ℂ) := ⟨φ, φ.continuous⟩
  have hnorm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_norm_restrict_cocompact f two_pos (φ.isBigO_cocompact_rpow (-2)) K).comp_tendsto
        Int.tendsto_coe_cofinite)
  have hS := ContinuousMap.summable_of_locally_summable_norm hnorm
  refine ⟨?_, ?_, ?_⟩
  · intro x
    let K : TopologicalSpace.Compacts ℝ := ⟨{x}, isCompact_singleton⟩
    have hs : Summable fun n : ℤ => ‖φ (x + n)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hnorm K)
      exact ContinuousMap.norm_coe_le_norm
        ((f.comp (ContinuousMap.addRight (n : ℝ))).restrict K) ⟨x, rfl⟩
    have hs' := (Equiv.neg ℤ).summable_iff.mpr hs
    refine hs'.congr fun n => ?_
    show ‖φ (x + ((-n : ℤ) : ℝ))‖ = ‖φ (x - n)‖
    rw [Int.cast_neg, ← sub_eq_add_neg]
  · intro x
    unfold OMA.S_mo_369329.periodize
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun m : ℤ => φ (x - m))]
    refine tsum_congr fun n => ?_
    show φ (x + 1 - n) = φ (x - ((n - 1 : ℤ) : ℝ))
    congr 1
    push_cast
    ring
  · have heq : OMA.S_mo_369329.periodize φ =
        ⇑(∑' n : ℤ, f.comp (ContinuousMap.addRight (n : ℝ))) := by
      funext x
      rw [← ContinuousMap.tsum_apply hS]
      unfold OMA.S_mo_369329.periodize
      rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => (f.comp (ContinuousMap.addRight (n : ℝ))) x)]
      refine tsum_congr fun n => ?_
      show φ (x - n) = φ (x + ((-n : ℤ) : ℝ))
      rw [Int.cast_neg, ← sub_eq_add_neg]
    rw [heq]
    exact map_continuous _

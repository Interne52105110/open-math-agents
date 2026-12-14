import OMAStatements.S_mo_349494
import Mathlib

/-!
Compose restrictions along incident cells and cancel the signed sums.
Evaluation commutes with each transfer. On the line a cycle is constant.
-/

open OMA.S_mo_349494 in
theorem OMA.solution : type_of% @OMA.S_mo_349494.main := by
  intro R C _ _ _ _ K L
  classical
  have const (f : ℤ → R) : (∀ i, lineBoundary f i = 0) ↔ ∃ a : R, ∀ i, f i = a := by
    simp only [lineBoundary, sub_eq_zero]
    constructor
    · intro h
      refine ⟨f 0, fun i => ?_⟩
      induction i using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [← h, add_sub_cancel_right]; exact ih
      | pred n ih => exact (h _).trans ih
    · rintro ⟨a,ha⟩ i
      rw [ha,ha]
  refine ⟨?_, ?_, const, ?_⟩
  · intro n
    apply LinearMap.ext
    intro x
    funext t
    simp only [sectionBoundary, cellularBoundary, LinearMap.comp_apply, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, map_sum,
      map_zsmul, Finset.smul_sum, LinearMap.zero_apply, Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    calc
      _ = ∑ u : Cells K.dim (n + 1), (K.sign n u t * K.sign (n+1) s u) •
          sectionTransfer L s.val t.val (x s) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases ht : t.val ≤ u.val
        · by_cases hu : u.val ≤ s.val
          · rw [mul_smul]
            simp [sectionTransfer, ht, hu, ht.trans hu, ← L.restriction_trans ht hu]
          · simp [K.nonface _ _ _ hu]
        · simp [K.nonface _ _ _ ht]
      _ = 0 := by rw [← Finset.sum_smul, K.cancellation, zero_smul]
  · intro P p n
    apply LinearMap.ext
    intro x
    funext t
    change P.eval t.val (p t.val) (sectionBoundary K L n x t) =
      pointBoundary K P p n (stratumEval K P p (n+1) x) t
    simp only [sectionBoundary, pointBoundary, cellularBoundary, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : t.val ≤ s.val
    · simp [sectionTransfer, pointTransfer, h, closedEval, L.restriction_refl, stratumEval]
    · simp [K.nonface _ _ _ h]
  · intro f hf h
    obtain ⟨a,ha⟩ := (const f).mp h
    obtain ⟨i,hi⟩ := hf.exists_notMem
    have hz : f i = 0 := by simpa [Function.support] using hi
    exact funext fun j => (ha j).trans ((ha i).symm.trans hz)

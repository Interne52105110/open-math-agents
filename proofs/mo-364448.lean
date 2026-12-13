import OMAStatements.S_mo_364448
import Mathlib

/-!
Telescope differences of values of a primitive, using permutation invariance of the sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364448.main := by
  have tel (m : ℕ) (y : Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin m)) :
      ∑ i : Fin m, (y (σ i).succ - y (σ i).castSucc) = y (Fin.last m) - y 0 := by
    rw [Equiv.sum_comp σ (fun i : Fin m => y i.succ - y i.castSucc), Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ y, Fin.sum_univ_castSucc y]
  have ti (m : ℕ) (x : Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin m))
      (f : ℝ → ℝ) (hf : Continuous f) :
      ∑ i : Fin m, ∫ s in x (σ i).castSucc..x (σ i).succ, f s =
        ∫ s in x 0..x (Fin.last m), f s := by
    have he (a b : ℝ) : (∫ s in a..b, f s) =
        (∫ s in (0 : ℝ)..b, f s) - ∫ s in (0 : ℝ)..a, f s :=
      (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 b)
        (hf.intervalIntegrable 0 a)).symm
    rw [he (x 0)]
    refine Eq.trans ?_ (tel m (fun i => ∫ s in (0 : ℝ)..x i, f s) σ)
    exact Finset.sum_congr rfl fun _ _ => he _ _
  constructor
  · intro m x κ σ h
    exact ⟨tel m x σ, ti m x σ κ h, ti m x σ _ h.abs⟩
  · intro m x c σ
    constructor
    · intro i
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    · rw [ti m x σ _ continuous_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

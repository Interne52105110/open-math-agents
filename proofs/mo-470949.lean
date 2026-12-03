import OMAStatements.S_mo_470949
import Mathlib

/-!
For bits `b`, put `x_i = i + 1 + c_i` with `c_i = 1/2` if `b i` and `c_i = 1/4` otherwise, and
sample the diagonal matrix with entries `x_i ^ (-α)`. The bases are positive, strictly increasing
and lie between `i + 1` and `2 (i + 1)`, which gives positivity, strict decrease and the power-law
bounds; the characteristic polynomial of a diagonal matrix is the product over its entries, and
the bits can be read back from the entries since `t ↦ t ^ (-α)` is injective on `t ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  have hα' : -α < 0 := by linarith
  have hc : ∀ (b : Fin n → Bool) (i : Fin n), (1 / 4 : ℝ) ≤ (if b i then 1 / 2 else 1 / 4) ∧
      (if b i then (1 / 2 : ℝ) else 1 / 4) ≤ 1 / 2 := by
    intro b i
    split_ifs <;> norm_num
  have hnn : ∀ i : Fin n, (0 : ℝ) ≤ (i.val : ℝ) := fun i => Nat.cast_nonneg i.val
  refine ⟨fun b => Matrix.diagonal
      (fun i => ((i.val : ℝ) + 1 + (if b i then 1 / 2 else 1 / 4)) ^ (-α)),
    fun b i => ((i.val : ℝ) + 1 + (if b i then 1 / 2 else 1 / 4)) ^ (-α), ?_, ?_⟩
  · intro b b' h
    funext i
    have h1 := congrFun (Matrix.diagonal_injective h) i
    beta_reduce at h1
    rw [Real.rpow_left_inj (by linarith [(hc b i).1, hnn i]) (by linarith [(hc b' i).1, hnn i])
      (neg_ne_zero.mpr hα.ne')] at h1
    have h2 : (if b i then (1 / 2 : ℝ) else 1 / 4) = (if b' i then (1 / 2 : ℝ) else 1 / 4) := by
      linarith
    revert h2
    cases b i <;> cases b' i <;> norm_num
  · intro b
    refine ⟨?_, ?_, Matrix.charpoly_diagonal _, ?_⟩
    · refine Matrix.PosSemidef.diagonal (fun i => ?_)
      exact Real.rpow_nonneg (by linarith [(hc b i).1, hnn i]) _
    · intro i j hij
      have h : i.val + 1 ≤ j.val := hij
      have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
      refine Real.rpow_lt_rpow_of_neg ?_ ?_ hα'
      · linarith [(hc b i).1, hnn i]
      · linarith [(hc b i).2, (hc b j).1]
    · intro i
      constructor
      · rw [← Real.mul_rpow (by norm_num) (by linarith [hnn i])]
        refine Real.rpow_le_rpow_of_nonpos ?_ ?_ hα'.le
        · linarith [(hc b i).1, hnn i]
        · linarith [(hc b i).2, hnn i]
      · refine Real.rpow_le_rpow_of_nonpos ?_ ?_ hα'.le
        · linarith [hnn i]
        · linarith [(hc b i).1]

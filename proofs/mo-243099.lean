import OMAStatements.S_mo_243099
import Mathlib

/-!
Take D = 1, A = -1 and the rotation X = !![0, -1; 1, 0], so X * X = -1 and X⁻¹ = -X = D X A.
At the identity the Newton operator H ↦ -H - D H A = -H + H vanishes, while the right side
D A - 1 = -2 is nonzero: no correction H exists.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  refine ⟨1, -1, !![0, -1; 1, 0], ?_, Matrix.isSymm_one.neg, ?_, ?_, ?_⟩
  · intro i j hij
    exact Matrix.one_apply_ne hij
  · rw [Matrix.det_fin_two_of]
    norm_num
  · apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · rintro ⟨H, hH⟩
    have h00 := congrFun (congrFun hH 0) 0
    norm_num at h00

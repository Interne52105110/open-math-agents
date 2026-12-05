import OMAStatements.S_mo_218699
import Mathlib

/-!
Q sends the all-ones vector to half of itself; induct on k using Q^(k+1) = Q * Q^k.
The second identity is a ring computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  have hQ : Matrix.mulVec Q (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' Q k, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hQ, smul_smul, pow_succ]

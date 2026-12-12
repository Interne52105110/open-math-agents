import OMAStatements.S_mo_160810
import Mathlib

/-!
Direct computation. Part 1 expands `T * Tinv` using the quadratic relation and
`q⁻¹ q = 1`. Part 2 is componentwise ring arithmetic, using `(1 - q) z = 1 - a²` for
the last identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160810.main := by
  constructor
  · intro R A _ _ _ q T hT
    dsimp only
    have hq : (↑q⁻¹ : R) * (q : R) = 1 := Units.inv_mul q
    have e1 : (↑q⁻¹ : R) * ((q : R) - 1) = 1 - ↑q⁻¹ := by rw [mul_sub, hq, mul_one]
    constructor
    · rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, hT, smul_add, smul_smul, smul_smul,
        e1, hq, one_smul, add_sub_cancel_left]
    · rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hT, smul_add, smul_smul, smul_smul,
        e1, hq, one_smul, add_sub_cancel_left]
  · intro R _ q a z hz
    dsimp only
    have hq : (↑q⁻¹ : R) * (q : R) = 1 := Units.inv_mul q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      refine Prod.ext ?_ ?_ <;> simp only [OMA.S_mo_160810.heckeMul] <;> ring
    · intro u v
      refine Prod.ext ?_ ?_ <;> simp only [OMA.S_mo_160810.heckeMul] <;> ring
    · intro u
      refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only [OMA.S_mo_160810.heckeMul] <;> ring
    · refine Prod.ext ?_ ?_ <;> simp only [OMA.S_mo_160810.heckeMul] <;> ring
    · refine Prod.ext ?_ ?_ <;> simp only [OMA.S_mo_160810.heckeMul]
      · linear_combination hq
      · ring
    · simp only [OMA.S_mo_160810.markov2, OMA.S_mo_160810.heckeMul]
      ring
    · simp only [OMA.S_mo_160810.markov2]
      linear_combination (↑q⁻¹ * z) * hz

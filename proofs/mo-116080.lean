import OMAStatements.S_mo_116080
import Mathlib

/-!
The statement is false. Take `q = 2`, so the constant is `1 - 1 / 4 = 3 / 4`. The prescribed
values on the basis give `B (C (e 0)) = (3 / 4) ^ 2 • e 3`, while
`C (B (e 0)) = 2 * (3 / 4) ^ 2 • e 3`. So the two operators do not commute, against the
required relation.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, ⟨-, -, -, -, hB0, hB1, -, -, hC0, -, hC2, -, -, -, -, -⟩,
    -, -, -, -, hBC, -, -⟩ := h 2 (by norm_num) (by norm_num) (by norm_num)
  have key := congrArg
    (fun T : Module.End ℂ OMA.S_mo_116080.V => T (OMA.S_mo_116080.e 0) 3) hBC
  simp only [Module.End.mul_apply, hC0, hB0, map_smul, hB1, hC2] at key
  simp only [Pi.smul_apply, OMA.S_mo_116080.e, Pi.single_eq_same, smul_eq_mul] at key
  norm_num at key

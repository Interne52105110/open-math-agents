import OMAStatements.S_mo_386620
import Mathlib

/-!
Cyclicity of the trace gives tr(ABC) = tr(BCA) and tr(BAC) = tr(CBA), hence the cyclic
symmetry; the two vanishing identities follow the same way. For the value one take
A = E₁₂, B = E₂₁ (so [A,B] = E₁₁ - E₂₂) and C = diag(1/2, -1/2, 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [OMA.S_mo_386620.omega, Matrix.sub_mul, Matrix.trace_sub]
    rw [Matrix.trace_mul_cycle B A C, Matrix.trace_mul_cycle B C A]
  · simp [OMA.S_mo_386620.omega]
  · rw [OMA.S_mo_386620.omega, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle B A A,
      sub_self]
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
    norm_num [OMA.S_mo_386620.omega, Matrix.trace_fin_three, Matrix.mul_fin_three] <;> rfl

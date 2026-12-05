import OMAStatements.S_mo_176020
import Mathlib

/-!
The components of F are u, u t and u t², so F 0 t = 0 and the derivatives in u at 0 are 1, t, t².
The identity u (u t²) = (u t)² is a ring identity. For the last part take a = (z - y)/2, b = x - z,
c = (y + z)/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [OMA.S_mo_176020.F]
    · show HasDerivAt (fun u : ℂ => u) 1 0
      exact hasDerivAt_id' 0
    · show HasDerivAt (fun u : ℂ => u * t) t 0
      have h := (hasDerivAt_id' (0 : ℂ)).mul_const t
      rw [one_mul] at h
      exact h
    · show HasDerivAt (fun u : ℂ => u * t ^ 2) (t ^ 2) 0
      have h := (hasDerivAt_id' (0 : ℂ)).mul_const (t ^ 2)
      rw [one_mul] at h
      exact h
  · intro u t
    show u * (u * t ^ 2) = (u * t) ^ 2
    ring
  · intro x y z
    refine ⟨(z - y) / 2, x - z, (y + z) / 2, ?_, ?_, ?_⟩ <;> ring

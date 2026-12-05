import OMAStatements.S_mo_250330
import Mathlib

/-!
The quadrics vanish on (1,t,t^2,t^3) by ring. The second coordinate recovers t, so the
parametrisation is injective. Evaluating a relation a Q1 + b Q2 + c Q3 = 0 at
(0,0,1,0), (1,0,1,0) and (1,0,0,1) gives c = 0, a - c = 0 and b = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun s t h => ?_, fun a b c h => ?_⟩
  · show (1:ℂ) * t ^ 2 - t ^ 2 = 0
    ring
  · show (1:ℂ) * t ^ 3 - t * t ^ 2 = 0
    ring
  · show t * t ^ 3 - (t ^ 2) ^ 2 = 0
    ring
  · exact congrFun h 1
  · have h1 : a * (0 * 1 - 0 ^ 2) + b * (0 * 0 - 0 * 1) + c * (0 * 0 - 1 ^ 2) = 0 :=
      h ![0, 0, 1, 0]
    have h2 : a * (1 * 1 - 0 ^ 2) + b * (1 * 0 - 0 * 1) + c * (0 * 0 - 1 ^ 2) = 0 :=
      h ![1, 0, 1, 0]
    have h3 : a * (1 * 0 - 0 ^ 2) + b * (1 * 1 - 0 * 0) + c * (0 * 1 - 0 ^ 2) = 0 :=
      h ![1, 0, 0, 1]
    exact ⟨by linear_combination h2 - h1, by linear_combination h3, by linear_combination -h1⟩

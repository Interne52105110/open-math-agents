import OMAStatements.S_mo_416163
import Mathlib

/-!
For each of the three actions, `hyper (act g a) = (det g)^2 * hyper a` is a polynomial
identity, so `hyper (act g a) - hyper a = (det g - 1) * (det g + 1) * hyper a`, which
`linear_combination` checks from `det g = 1`. Non-constancy: `hyper 0 = 0` while the tensor
with `a 0 0 0 = a 1 1 1 = 1` and all other entries zero has `hyper = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hdet => ?_, ?_⟩
  · rw [Matrix.det_fin_two] at hdet
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_416163.hyper, OMA.S_mo_416163.act1, Fin.sum_univ_two]
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) *
        ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 -
          4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))
        * hdet
    · simp only [OMA.S_mo_416163.hyper, OMA.S_mo_416163.act2, Fin.sum_univ_two]
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) *
        ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 -
          4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))
        * hdet
    · simp only [OMA.S_mo_416163.hyper, OMA.S_mo_416163.act3, Fin.sum_univ_two]
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) *
        ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 -
          4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))
        * hdet
  · refine ⟨0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [OMA.S_mo_416163.hyper]

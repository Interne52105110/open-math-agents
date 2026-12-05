import OMAStatements.S_mo_438471
import Mathlib

/-!
Antisymmetry gives `A 0 0 = A 1 1 = 0` and `A 1 0 = -A 0 1`, so with `t = A 0 1` we get
`A = t • J` and `det A = t ^ 2`. Open half-lines are connected, and their union is the
set of nonzero reals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A hA
    have h : ∀ i j, A j i = -A i j := fun i j => congrFun (congrFun hA i) j
    have e0 : A 0 0 = 0 := by linarith [h 0 0]
    have e1 : A 1 1 = 0 := by linarith [h 1 1]
    have e2 : A 1 0 = -A 0 1 := h 0 1
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_438471.J, e0, e1, e2]
    · rw [Matrix.det_fin_two, e0, e1, e2]
      ring
  · ext t
    constructor
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
    · intro h
      exact h.lt_or_gt.symm

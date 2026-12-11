import OMAStatements.S_mo_304225
import Mathlib

/-!
The statement is false without general-position assumptions. Take n = 2, rows 0 and 2 constant
equal to the origin, and row 1 equal to (2,0), (0,0), (-2,0), (0,0), (0,0), (0,0). All points lie
on the circles of radius 1 centred at (1,0) and (-1,0), every face is concyclic (two of its four
points are the origin), row 0 is concyclic, but row 1 contains three distinct collinear points,
so it lies on no circle.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304225.main) := by
  intro h
  have h2 := h 2
    (fun i j => if i.val = 1 then
      (if j.val = 0 then ((2 : ℝ), (0 : ℝ)) else if j.val = 2 then (-2, 0) else (0, 0))
      else (0, 0))
    (fun k => if k.val = 2 then ((-1 : ℝ), (0 : ℝ), (1 : ℝ)) else (1, 0, 1)) ?_ ?_ ?_
  · obtain ⟨-, c, hc⟩ := h2 1
    have h0 : ((2 : ℝ) - c.1) ^ 2 + ((0 : ℝ) - c.2.1) ^ 2 = c.2.2 ^ 2 := hc 0
    have h1 : ((0 : ℝ) - c.1) ^ 2 + ((0 : ℝ) - c.2.1) ^ 2 = c.2.2 ^ 2 := hc 1
    have h3 : ((-2 : ℝ) - c.1) ^ 2 + ((0 : ℝ) - c.2.1) ^ 2 = c.2.2 ^ 2 := hc 2
    nlinarith
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_304225.On]
  · exact ⟨(1, 0, 1), fun j => by norm_num [OMA.S_mo_304225.On]⟩
  · intro i j
    refine ⟨if j.val = 0 then ((1 : ℝ), (0 : ℝ), (1 : ℝ)) else (-1, 0, 1), ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_304225.On]

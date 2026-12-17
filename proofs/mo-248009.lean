import OMAStatements.S_mo_248009
import Mathlib

/-!
Evaluate the chart identity at second coordinate zero and compare classes.
-/

open OMA.S_mo_248009 in
theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  intro T R S H B pr ps zr zs a ξ η l r cl pull eps alb ha hr hs hc hchart hcl he hb hinj
  apply hinj
  rw [he, hb]
  apply hcl
  intro t x
  have h := congrArg Prod.snd (hchart t (x, zr))
  simp only [changeChart, liftMap, ha, hr, hs] at h
  exact (hc _ _).trans h
